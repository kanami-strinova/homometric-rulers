"""Generate the explanatory diagram with ReportLab. Coordinates are exact."""
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from pathlib import Path
import os
os.chdir(Path(__file__).parent)
q,L=6,4
b=q*L
N=q*b
D=18*N
x,y,t=2,5,3
s=y*b+x*q+t
h=D-s
U=set(range(0,b,q))|set(range(N,7*N+1,q))|{8*N-j*b for j in range(q)}
V=set(range(q))|{10*N-(b+1)*i for i in range(q)}
A={u+v for u in U for v in V}
B={u+10*N-v for u in U for v in V}
P=lambda S: sorted(z for z in S if z+h in S)
assert P(A)==[10,11,12,13,14,15] and P(B)==[12,37,62,87,106,131]
c=canvas.Canvas("starts.pdf",pagesize=(454,120),pageCompression=1)
c.setTitle("Origins of six pairs at one lag")
ink="#142f41"
def text(x,y,words,color=ink,bold=False,size=9,mid=False):
    c.setFillColor(HexColor(color))
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    (c.drawCentredString if mid else c.drawString)(x,y,words)
def X(x):
    return 50+387*x/s
text(0,105,"Lag 2,457",bold=True,size=10)
text(75,105,"Each dot marks one starting position. The paired endpoint lies 2,457 units to its right.",size=8.8)
for i in [0,30,60,90,120,135]:
    c.setStrokeColor(HexColor('#d2dce2'))
    c.setLineWidth(.45)
    c.line(X(i),17,X(i),89)
    text(X(i),6,str(i),'#4a6674',size=8,mid=True)
for S,name,yy,col in [(A,'A',75,'#ab4c19'),(B,'B',34,'#006a70')]:
    c.setStrokeColor(HexColor('#93a7b2'))
    c.setLineWidth(.6)
    c.line(X(0),yy,X(s),yy)
    text(3,yy-3,name,col,True,11)
    for i in P(S):
        c.setFillColor(HexColor(col))
        c.circle(X(i),yy,1.24 if name=='A' else 2.9,stroke=0,fill=1)
        if name=='B':
            text(X(i),yy+7,str(i),col,True,8.5,True)
text(104,81,"10, 11, 12, 13, 14, 15",'#ab4c19',True,8.5)
c.showPage()
c.save()

