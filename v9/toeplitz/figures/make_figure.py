"""Regenerate the vector figure and verify the finite example in Section 5.
Uses only the Python standard library. Run Tectonic on rulers.tex afterwards.
"""
from fractions import Fraction
from math import isqrt
from pathlib import Path
from collections import Counter


def counts(points):
    return Counter(i - j for i in points for j in points if i >= j)


def rulers(m):
    low = set(range(0,m,2)) | set(range(m-isqrt(m),m))
    a = {i + m*j for i in low for j in (0,1,3)}
    b = {i + m*j for i in low for j in (0,2,3)}
    ma = counts(a)
    assert ma == counts(b) and len(ma) == 4*m
    assert a != b and a != {4*m-1-x for x in b}
    ratios=[]
    for k in (1,2):
        sub = counts(b | {i-k for i in b})
        ratios.append(max(Fraction(sub[h], ma[h]) for h in ma))
    return a, b, ma, ratios


def emit(a,b,ma):
    lines = [r"""\documentclass[11pt]{article}
\usepackage[paperwidth=448pt,paperheight=146pt,margin=0pt,noheadfoot]{geometry}
\usepackage{lmodern,xcolor}
\definecolor{ink}{HTML}{173D51}
\definecolor{pool}{HTML}{15746C}
\pagestyle{empty}
\setlength{\parindent}{0pt}
\setlength{\unitlength}{1pt}
\begin{document}
\noindent\begin{picture}(447,145)
\color{ink}
\put(5,128){\makebox(18,9)[r]{$A$}}
\put(5,106){\makebox(18,9)[r]{$B$}}
\put(5,43){\makebox(18,9)[r]{$m_h$}}
\put(34,132){\line(1,0){403.2}}
\put(34,110){\line(1,0){403.2}}
\put(33,16){\line(1,0){405}}
\put(34,16){\line(0,1){67.5}}
\put(3,80){\makebox(26,7)[r]{\small 30}}
\put(3,13){\makebox(26,7)[r]{\small 0}}
\color{black!25}
\put(34,83.5){\line(1,0){403.2}}
\put(34,49.75){\line(1,0){403.2}}"""]
    for h in (0,16,32,48,63):
        x=34+6.4*h
        lines.extend([r"\color{ink}",
                      r"\put(%.1f,1){\makebox(0,9){\small %d}}"%(x,h)])
        if h in (16,32,48):
            lines.extend([r"\color{black!25}",
                          r"\put(%.1f,99){\line(0,1){43}}"%(x-3.2)])
    for marks,y,col in [(a,132,"ink"),(b,110,"pool")]:
        lines.append(r"\color{%s}"%col)
        for i in sorted(marks):
            lines.append(r"\put(%.1f,%d){\circle*{4.4}}"%(34+6.4*i,y))
    lines.append(r"\color{ink}")
    for h in range(64):
        lines.append(r"\put(%.1f,16){\rule{3.6pt}{%.2fpt}}"%(32.2+6.4*h,2.25*ma[h]))
    lines.extend([r"\end{picture}",r"\end{document}"])
    Path(__file__).with_name("rulers.tex").write_bytes(("\n".join(lines)+"\n").encode("ascii"))


if __name__ == "__main__":
    for m in (16,64,256,1024):
        a,b,ma,ratios=rulers(m)
        if m==16:
            emit(a,b,ma)
        print(m,len(a),*[str(r) for r in ratios])
