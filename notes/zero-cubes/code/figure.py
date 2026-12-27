from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.pdfbase import pdfmetrics
for fam,file in [('label','Sans'),('bold','Sans-Bold'),('math','Serif-Bold')]:
    pdfmetrics.registerFont(TTFont(fam,'/usr/share/fonts/truetype/dejavu/DejaVu'+file+'.ttf'))
c=canvas.Canvas('two-faces.pdf',pagesize=(455,136))
ink='#132C3A'; teal='#006557'; hot='#A63824'
def txt(x,y,s,font='label',size=10,col=ink):
    c.setFillColor(HexColor(col)); c.setFont(font,size); c.drawCentredString(x,y,s)
def line(x,y,u,v,col='#849C9C'):
    c.setStrokeColor(HexColor(col));c.setLineWidth(.95);c.line(x,y,u,v)
def arr(x,y,u,v):
    line(x,y,u,v,teal)
    if y==v:
        for h in [3,-3]:line(u-5,y+h,u,y,teal)
    else:
        for h in [3,-3]:line(x+h,v+5,x,v,teal)
for a,x0 in enumerate([40,315]):
    txt(x0+50,123,['First face','After one more shift'][a],'bold',10)
    for i in range(2):
        for j in range(2):
            x=x0+100*i;y=91-63*j;z=a+i+j-1
            c.setFillColor(HexColor('#FBEAE6' if z==2 else '#ECF3F3'))
            c.circle(x,y,14,fill=1,stroke=0)
            txt(x,y-5,str(z).replace('-','−'),'math',14,hot if z==2 else ink)
            if i==0:arr(x+19,y,x+81,y);txt(x+50,y+5,'+1','bold',9,teal)
            if j==0:arr(x,y-18,x,y-45);txt(x+14,y-35,'+1','bold',9,teal)
arr(179,60,276,60)
txt(227.5,70,'+1 at every corner','bold',9,teal)
txt(227.5,41,'same index shift','label',8)
c.save()
