"""Optional. Recreate scan.pdf with ReportLab and the Lato fonts in TeX Live."""
from pathlib import Path
from subprocess import check_output
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
from check_growth import load

for style in ("Regular", "Bold"):
    font = check_output(["kpsewhich", "Lato-"+style+".ttf"], text=True).strip()
    pdfmetrics.registerFont(TTFont(style, font))
rows, S = load()
N = len(rows)
e = {n: (a, b) for n, a, b, _, _ in rows}
g = {n: (c, d) for n, _, _, c, d in rows}
c = Canvas(str(Path(__file__).resolve().parent.parent/"scan.pdf"), pagesize=(540, 187), invariant=True)
c.setTitle("The first crossings of 0 and 1/2 through degree 5040")
c.setAuthor("Joris Esch")
navy, slate, gray, red = "#193A51", "#465B69", "#CBD4DB", "#A83219"

def line(x, y, a, b, color=gray, w=0.45):
    c.setStrokeColor(HexColor(color))
    c.setLineWidth(w)
    c.line(x,y,a,b)

def label(x, y, text, align="left", size=9, color=slate, bold=False):
    c.setFont("Bold" if bold else "Regular", size)
    c.setFillColor(HexColor(color))
    {"left":c.drawString,"right":c.drawRightString,"center":c.drawCentredString}[align](x,y,str(text))

def point(x, y, radius, color, white=False):
    c.setFillColor(HexColor(color))
    c.setStrokeColor(HexColor("#FFFFFF"))
    c.setLineWidth(0.6)
    c.circle(x,y,radius,fill=1,stroke=int(white))


def panel(offset, values, first, title):
    def x(n):
        return offset+27+231*n/5100
    def y(z):
        return 69+138*z
    def mean(n):
        return sum(values[n])/(2*S)

    label(offset, 176, title, size=11.5, color=navy, bold=True)
    x0, x1 = x(0), x(5100)
    c.setFillColor(HexColor("#F1F6F8"))
    c.rect(x0, y(0), x1-x0, y(.5)-y(0), stroke=0, fill=1)
    for j in [-.3, -.15, 0, .25, .5]:
        main = j in (0, .5)
        line(x0, y(j), x1, y(j), slate if main else gray, .75 if main else .4)
        if j != -.15:
            label(x0-5, y(j)-3.2, {0:'0',.5:'0.5',.25:'0.25',-.3:'−0.3'}[j], 'right', 9.3)
    for n in range(0, 5001, 1000):
        line(x(n), 19, x(n), 22, slate)
        label(x(n), 7, n, 'center', 9)
    for n in range(1,N):
        point(x(n), y(mean(n)), .62, '#367288' if values[n][0] >= 0 else '#BD5136')
    point(x(2), y(mean(2)), 1.65, navy, True)
    for n,dx,dy in [(first,-20,-24), (N,-31,159-y(mean(N)))]:
        xx, yy = x(n), y(mean(n))
        line(xx, yy, xx+dx, yy+dy, red, .8)
        point(xx, yy, 2.8, red, True)
        label(xx+dx-3, yy+dy-3.4, n, 'right', 10.3, red, True)

panel(0,e,3076,'A    All orders, normalized mean')
line(270, 4, 270, 185, gray, .6)
panel(274,g,2836,'B    Squarefree orders')
c.save()
