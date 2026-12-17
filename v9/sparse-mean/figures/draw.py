"""Recreate Figure 1 from the rate formula only (no simulations)."""
from pathlib import Path
import numpy as np
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.ticker import FixedLocator, FuncFormatter

mpl.rcParams.update({"font.family": "DejaVu Sans", "font.size": 10.5,
                     "pdf.fonttype":42,"ps.fonttype":42,"axes.spines.top":False,
                     "axes.spines.right":False,"axes.spines.left":False,
                     "axes.edgecolor":"#88949f","axes.labelcolor":"#1f3041",
                     "xtick.color":"#1f3041","ytick.color":"#1f3041",
                     "mathtext.fontset":"dejavusans"})
u=np.linspace(0,12,481)
fig,ax=plt.subplots(figsize=(6.30,2.85),layout="constrained")
for nu,color,style in [(2,"#143657","-"),(4,"#02796F","--"),(8,"#a04e16",":")]:
    z=2*u/nu
    y=np.divide(np.expm1(z),z,out=np.ones_like(z),where=z!=0)
    ax.plot(u,y,c=color,ls=style,lw=2.15)
    ax.text(12.2,y[-1],r"$\nu=%d$"%nu,va="center",color=color,fontsize=11)
ax.set_yscale("log")
ax.set_ylim(.72,3.5e4)
ax.set_xlim(0,13.65)
ax.xaxis.set_major_locator(FixedLocator(range(0,13,2)))
ax.yaxis.set_major_locator(FixedLocator([1,10,100,1000,10000]))
ax.yaxis.set_major_formatter(FuncFormatter(lambda t,i:f"{int(t):,}"))
ax.minorticks_off()
ax.tick_params(axis="y", length=0)
ax.set_xlabel(r"$u=\log(1+p/k)/n$")
ax.set_ylabel(r"Normalized factor $F_\nu(u)$")
ax.grid(axis="y",lw=.55,color="#c8cfd3")
ax.set_axisbelow(True)
fig.savefig(Path(__file__).with_name("moment-curves.pdf"),
            metadata={"Title":"Normalized moment factors", "Creator":"Matplotlib",
                      "CreationDate":None, "ModDate":None})
