"""Use in a trusted local project after building, via 'lake env python Recheck.py'.
Export the theorem names and every dependency. Recheck the same export with
the tools supplied by the pinned Lean distribution. No source is uploaded.
This is a local cross-check, not a sandboxed comparator run.
"""
import sys, subprocess as sp, pathlib, json, os, hashlib, tempfile
names = ["TV.tree_variance","TV.stability","TV.sharpness","TV.path_witness","TV.star_witness","TV.minimum","TV.maximum","TV.nonpath_gap","TV.nonstar_gap","TV.path_formula","TV.star_variance","TV.thin_iff","TV.forest_variance","TV.forest_bounds","TV.forest_gap","TV.forest_stability","TV.partition_gaps","TV.partition_witness"]
jobs = 2
def run(args,**kw):
    return sp.run(args,check=True,**kw)
def main():
    os.environ['LEAN_NUM_THREADS']=str(jobs)
    exe=pathlib.Path(sp.check_output(["lean","--print-prefix"],text=True).strip())/'bin'
    def prog(x): return str(exe/(x + ('.exe' if os.name=='nt' else '')))
    with tempfile.TemporaryDirectory(prefix='tv-export-') as name:
        tmp=pathlib.Path(name)
        js=tmp/'proof.ndjson'
        print("Targets", *names,flush=True)
        with js.open('wb') as f:
            run([prog('leanexport'),'TreeVariance','--',*names],stdout=f)
        digest=hashlib.sha256()
        with js.open('rb') as f:
            for data in iter(lambda: f.read(1<<20),b''): digest.update(data)
        print(js.stat().st_size,'bytes. SHA256',digest.hexdigest(),flush=True)
        with js.open('rb') as f: print(f.readline().decode('utf-8').strip(),flush=True)
        cfg=tmp/'nano.json'
        cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(js),
                   permitted_axioms=["propext","Quot.sound","Classical.choice"],
                   unpermitted_axiom_hard_error=True,num_threads=jobs,
                   nat_extension=True,string_extension=True)),encoding='utf-8')
        failed=[]
        for checker,args in [
            ('lean4lean',['--import',js]),
            ('nanoda_bin',[cfg]),
            ('con-leche',[f'--jobs={jobs}',js]),
            ('con-ron',[js]),
            ('leanchecker-paranoid',['--from-export',js]),
            ('leanchecker',['--from-export',js])
        ]:
            print("Checking",checker,flush=True)
            proc=sp.run([prog(checker),*args])
            print(checker,'exit',proc.returncode,flush=True)
            if proc.returncode!=0:failed.append(checker)
        if failed:sys.exit('Failed: '+', '.join(failed))
        print('All export checks passed.')
if __name__=='__main__':
    main()
