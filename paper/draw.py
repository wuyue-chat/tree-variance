"""Regenerate the vector diagrams in the paper. Requires ReportLab only."""
import os
from pathlib import Path
from math import cos, sin, radians
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

os.environ["SOURCE_DATE_EPOCH"] = "1797811200"
OUT = Path(__file__).resolve().parent / 'figures'
OUT.mkdir(exist_ok=True)

def polar(center, r, degrees):
    t = radians(degrees)
    return center[0]+r*cos(t), center[1]+r*sin(t)

def draw(name, width, points, edges, centers):
    assert len(edges)==len(points)-1
    pdf=Canvas(str(OUT/(name+'.pdf')), pagesize=(width,98), invariant=1,
               pageCompression=1, pdfVersion=(1,5))
    pdf.setTitle(name)
    pdf.setAuthor('GPT-6.3 Astra')
    pdf.setLineWidth(1.25)
    pdf.setStrokeColor(HexColor('#203747'))
    for a,b in edges:
        pdf.line(*points[a],*points[b])
    for i,(x,y) in enumerate(points):
        assert 4<x<width-4 and 4<y<94
        if i in centers:
            pdf.setFillColor(HexColor('#07685f'))
            pdf.setStrokeColor(HexColor('#07685f'))
            pdf.circle(x,y,3.75,fill=1,stroke=1)
        else:
            pdf.setFillColor(HexColor('#ffffff'))
            pdf.setStrokeColor(HexColor('#203747'))
            pdf.circle(x,y,2.95,fill=1,stroke=1)
    pdf.showPage()
    pdf.save()

# Vertex indices agree with TV.claw and TV.twin.
p=(62,36)
u=[p]+[polar(p,r,d) for r in [26,52] for d in [90,210,330]]
ue=[(0,i) for i in [1,2,3]]+[(i,i+3) for i in [1,2,3]]
draw('U7',124,u,ue,{0})
a,b=(53,49),(157,49)
w=[a]+[polar(a,42,d) for d in [60,120,180,240,300]]+[(105,49),b]
w+=[polar(b,42,d) for d in [-120,-60,0,60,120]]
we=[(0,i) for i in range(1,7)]+[(6,7)]+[(7,i) for i in range(8,13)]
draw('W13',210,w,we,{0,7})

# README illustration. Reuse the same point lists and graph edges as the paper.
def diagram():
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 920 280" role="img" aria-labelledby="title desc">',
        '<title id="title">The two trees attaining the sharp variance gaps</title>',
        '<desc id="desc">On the left the once-subdivided claw has seven vertices. On the right two five-leaf stars are connected by a path of two edges.</desc>',
        '<rect width="920" height="280" rx="14" fill="#f5f8f8"/>',
        '<path d="M460 23V257" stroke="#ccd9dc" stroke-width="1.5"/>',
    ]
    def panel(x, points, edges, offset, scale, roots, color, heading, caption):
        svg.append(f'<g text-anchor="middle" font-family="Arial,Helvetica,sans-serif">'
                   f'<text x="{x}" y="37" fill="#162d3b" font-size="21" font-weight="600">{heading}</text>'
                   f'<text x="{x}" y="253" fill="{color}" font-size="19">{caption}</text></g>')
        coords=[(x+(i-offset[0])*scale,140-(j-offset[1])*scale) for i,j in points]
        for i,j in edges:
            a,b=coords[i]
            c,d=coords[j]
            svg.append(f'<path d="M{a:.2f} {b:.2f}L{c:.2f} {d:.2f}" stroke="#345361" stroke-width="2.8"/>')
        for i,(a,b) in enumerate(coords):
            fill=color if i in roots else "#ffffff"
            r=8.5 if i in roots else 6.8
            svg.append(f'<circle cx="{a:.2f}" cy="{b:.2f}" r="{r}" fill="{fill}" stroke="{color}" stroke-width="3"/>')
    panel(230,u,ue,(62,49),1.87,{0},"#006c62","Path gap  ·  7 vertices","0.002287268")
    panel(690,w,we,(105,49),1.91,{0,7},"#934022","Star gap  ·  13 vertices","0.179023638")
    svg.append('</svg>')
    (OUT/'witnesses.svg').write_text('\n'.join(svg)+'\n',encoding='utf-8')

diagram()
