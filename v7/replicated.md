# Replication at the low digit and an all-radius minimax lower bound

Unsigned proof note. The fixed high template and the integer placement are from [v5, Sections 3, 5 and 6](https://github.com/kanami-strinova/homometric-rulers/blob/v5/v5/paper/addendum-review.tex). The statistical model and progression prior are those in [the local minimax draft](https://github.com/kanami-strinova/homometric-rulers/blob/v6/v6/minimax/minimax.tex). Replication, its carry analysis and the resulting bound here require separate verification from the one-copy Lean development.

## 1. Statement and the reason for replication

Observe \(n\ge1\) independent centered real Gaussian vectors on a fixed complete ruler in \([0,d-1]\). All intervals of marks below are integer intervals. The parameter set consists of positive definite Toeplitz matrices at operator distance at most \(0<r\le1\) from the unit-diagonal MA(1) matrix \(T_0\) with lag-one value \(a\), \(|a|\le1/2\). Write \(m_h(S)=|\{u\in S:u+h\in S\}|\). Completeness means that every \(m_h(S)\) for \(0\le h<d\) is positive, and homometry means equality of the entire count vectors. Let \(\mathcal M_S\) be the minimax squared Frobenius risk over all measurable estimators and let \(\mathcal R\) maximize \(\mathcal M_A/\mathcal M_B\) over ordered complete homometric pairs with \(|A|^2\le Qd\), allowing identical designs. Put

\[
 H=T_0+rI,\qquad \eta=\frac{1-2|a|+r}{1+r},\qquad
 L=\frac d{nr^2},\qquad X=\min(Q^{1/5},\eta^{-1/2}).
\]

**Proposition.** There are absolute \(c>0\) and \(Q_0\) such that for every real \(Q\ge Q_0\), every integer \(d\ge Q\), all \(n\ge1\) and the full parameter range above,

\[
 \boxed{\displaystyle \mathcal R\ge c\bigl(1+\min\{Q^{3/5},\eta^{-3/2},Q/L\}\bigr).}
\]

The one-copy construction spends only order \(X^5\) of the available budget. When \(X\ll Q^{1/5}\), use \(q\asymp Q/X^5\) copies of the sparse exceptional digit. This gives \(q\) times as many isolated pairs in the first design and at least \(q/2\) independent windows for filtering in the second. The progression supporting the prior keeps the original step. This note proves a lower bound. A matching upper bound throughout the off-critical region needs a separate argument.

## 2. The integer parameters and the two low alphabets

First take any sufficiently large multiple \(M\) of ten and any integer \(q\ge1\), with \(\eta M^2\le1\). Write

\[
 D=6M+6,\quad p=100D,\quad K=qM^4,\quad N=pK,\quad
 F=D[0,4],\quad G=\{0,3\},\quad C=F-G.
\]

Here \(N\) replaces the low length called \(n\) in v5, and \(J\) below replaces the outer progression length called \(N\) there. The sample size \(n\) has no role in the geometry.

Use the v5 special digits
\[
 R_*=2[2,M/2],\qquad S_*=5\mathbb Z\cap[0,4D+M],\qquad \mathcal X=R_*-G .
\]
Each \(\xi\in\mathcal X\) has unique representations \(\xi=b_*-g=s_*-f\) with the four entries in \(R_*,G,S_*,F\), respectively. For the first representation use parity. For the second choose the unique \(f\in F\) making \(\xi+f\) divisible by five, since \(D\equiv1\bmod 5\). In particular \(|\mathcal X|=M-2\) and \([3,M-2]\subset\mathcal X\).

Choose \(R_f,S_f\subset[10D,90D-1]\) as in v5. In each color forbid nonzero differences in \((F-F)\cup(G-G)\) modulo \(p\), and between colors forbid \(s-b\in C\bmod p\). Every other residue occurs as \(s-b\) at least \(c_0p\) times. For completeness, the graph on the two colors has maximum degree 20. Keep a vertex if its independent fair bit is one and all neighboring bits are zero. Each permitted residue has a matching of size at least \(0.6p\) before selection by intersection of two translates of sets of size \(0.8p\) in the cyclic group. Each matching edge survives with probability at least \(2^{-42}\). Changing one bit changes at most 21 retained vertices and hence at most 21 edges of that matching. The bounded differences inequality and a union bound over at most \(p\) residues give the claim uniformly in \(q\).

The new alphabets are

\[
 R=(R_*+p[0,q-1])\ \cup\ (R_f+p[0,K-1]),\qquad
 S=(S_*\cup S_f)+p[0,K-1].
\]

The four sums of \(R,S\) with \(F,G\) are direct and contained in \([0,N-1]\). Inside each \(p\)-cell all special sums lie below \(9D\), all filler sums lie between \(10D\) and \(94D\), and no sum wraps. For \(R_*+F\) use \(M<D\), for \(R_*+G\) use parity, for \(S_*+F\) use residues modulo five and for \(S_*+G\) use residues zero and three. Filler directness follows from the forbidden differences. The sums \(R_*+F\) and \(S_*+G\) have internal spacing at least two. This spacing persists across cells and across the boundaries of consecutive \(N\)-digits because of the upper margin \(p-94D\).

## 3. Fixed high digits and placement

Set \(z=12,\ H_0=1260,\ \Lambda=60N,\ T=H_0\Lambda=\tau N,\ \tau=75600\). Enumerate \(\mathcal P=\{1,2,5,15,17\}=\{x_0,\ldots,x_4\}\) increasingly. Use

\[
\begin{aligned}
 U_1&=\Lambda\mathcal P+R,& U_2&=S+12N[0,4],\\
 V_1&=\Lambda(21+6H_0)[0,59]+F,\\
 V_2&=\{\Lambda(x_i+6H_0(60+i)):0\le i<5\}+N[0,11]+G,\quad
 V=V_1\cup V_2,\quad v=\max V .
\end{aligned}
\]

The high coefficients are \(7581j'\) for \(0\le j'<60\), then \(453601,461162,468725,476295,483857\). Distinct high groups differ by more than 1300 in these units. Thus a group is uniquely read even after adding \(U_1\) or \(U_2\). Within a group the high label of \(U_1\), if present, is separated by \(\Lambda\). The remaining index is \(j\), \(12i\), \(12i+j\) or zero, with \(0\le i<5\), \(0\le j<12\). Section 2 now gives directness. Reflection \(V\mapsto v-V\) preserves directness since the difference set of \(V\) is symmetric. All local blocks fit in \([0,w]\) with \(w=400T\). Indeed \(v=29031431N+3\) and \(\max(U_1\cup U_2)\le1021N\).

Write \(V=\bigcup_{\nu\in V_*}(N\nu+F_\nu)\), \(F_\nu\in\{F,G\}\). The indices are \(60\cdot7581j'\) and \(60(x_i+6H_0(60+i))+j\). They are distinct modulo \(\tau\), by looking first modulo 60 and then modulo \(H_0\), where the high labels are \(21j'\) and the five \(x_i\). Any two distinct indices at distance less than \(\tau\) differ by at most 11 by the high-group spacing. The extreme groups give

\[
 N[0,11]+F+(3-G)\subset v-(V-V).
\]

Here are the details ensuring that placement is uniform even for arbitrarily large \(q\). Put \(E=d-1-v,\ t=2000,\ C_0=2t,\ K_0=4C_0+8\). For sufficiently large \(d/N\), take the largest \(J\equiv1\bmod t\) satisfying \(T(J^2+K_0J)\le E\). Testing \(J+t\) gives
\[
 E<T(J^2+(K_0+2t+1)J)
\]
once \(J>t^2+K_0t\). In particular \(d\asymp TJ^2\). The main part of \(U\) is
\[
 U_{\rm main}=Y+\big((U_1+Tt[0,J-1])\cup(U_2+T(C_0J+J[0,J-1]))\big).
\]
Define \(h_0=C_0JT+w,\ h_1=T(J^2+(C_0-t-1)J)-w\). For a middle lag \(h_0\le h\le h_1\) and a local pair \(x,y\) from types one and two with \(y-x\equiv h\bmod T\), the shift index \(\ell'=(h-y+x)/T\) lies in \([C_0J,J^2+(C_0-t-1)J]\). There is exactly one solution
\[
 \ell'=C_0J+Jb-ti,\qquad 0\le b,i<J .
\]
Modulo \(J\) fixes \(i\), since \(\gcd(J,t)=1\). The interval gives \(0\le b\le J-1\). Thus all pairs having the same **ordinary** difference receive the same two translations. The main intervals have gaps at least \(2w\). For \(J\) large we have \(h_0/d=O(1/J)\), \(h_1\ge d/2\) and \(d-h_1>2N\).

### Auxiliary mask and margins

The auxiliary mask is needed for every \(N=pqM^4\). Put \(\mathcal B=\{\pm3,\pm D,\pm2D,\pm3D,\pm4D\}\). There exists \(W\subset[0,\lfloor4N/5\rfloor]\) containing zero, avoiding differences in \(\mathcal B\), with ordered difference and sum counts satisfying

\[
 d_W(t')\gtrsim N\quad(|t'|\le0.55N,\ t'\notin\mathcal B),\qquad
 s_W(t')+s_W(t'-3)\gtrsim t'+1\quad(0\le t'\le1.1N).
\]

For uniformity in \(q\) use the direct probability estimate in v5 Section 5.3. The polynomial relation between the number of families and the prefix length used in the one-copy counting appendix need not hold here. Let \(l=\lfloor\sqrt D\rfloor\). Prescribe in \([0,l]\) exactly the residues \(0,1,2\bmod6\). They avoid \(\mathcal B\). For \(0\le t'\le3l/2\), write \(t'=6k+b+e,\ 0\le b\le2,\ e\in\{0,3\}\). With \(U'=\lfloor l/6\rfloor,\ V'=\lfloor(l-b)/6\rfloor\), pairs \((6i,6(k-i)+b)\) number at least
\(\min(k+1,U'+1,V'+1,U'+V'-k+1)\ge(t'+1)/48\) for large \(l\).

Delete the prefix and all its prescribed vertices' forbidden neighbors from random selection. This deletes at most \(11(l+1)\) sites. On remaining sites independently select with probability one half and keep only selected vertices without selected neighbors in the forbidden-difference graph. For \(3l/2<t'<100l\) use prescribed \(x\le l/4\) and available \(t'-x\in(l+3,D)\). There are order \(l\) candidates. For \(100l\le t'\le1.1N\), start with at least \(\min(t'+1,1.6N-t'-1)\) sum candidates and discard at most \(22(l+1)+11\) for removed sites, equality and forbidden differences. Order \(t'+1\) remain. For allowed nonzero differences the initial count is at least \(0.25N\) before \(O(l)\) deletions. Difference zero follows from any realized nonzero count. Each admissible pair survives with probability at least \(2^{-22}\), and changing a bit affects at most 22 ordered pairs at a fixed target. Only the candidate sites and their neighbors matter. Bounded differences therefore gives a total failure bound
\[
 O\left(Ne^{-cN}+le^{-cl}+\sum_{j\ge100l}e^{-cj}\right)=o(1)
\]
uniformly over \(q\ge1\), since \(N\ge pM^4\). In particular no factor \(q\) multiplies the two small-sum terms. The sets \(W+F,W+G\) are direct and have diameter below \(N\).

For clarity the auxiliary placement is as follows. Let \(v_*=\max V_*\) and choose a maximal \(B_*\subset[0,v_*]\) containing zero with \(B_*+V_*\) direct. Its difference set plus \(V_*-V_*\) covers \([-v_*,v_*]\) by maximality and symmetry. Set
\[
\begin{aligned}
 e_0&=2v_*+1,\quad a_0'=\lceil\sqrt{(C_0+2)\tau J/e_0}\rceil,\\
 U_0&=N\big(B_*+e_0([0,a_0'-1]\cup a_0'[1,a_0'])\big)+W,\\
 b_0&=\lceil\sqrt{J}\rceil,\quad B_0=500,\quad g_0=B_0Tb_0,\quad
 \ell_0=\lceil(K_0+2t+3)TJ/g_0\rceil,\\
 U_L&=N\cdot12[0,\tau/12-1]+W+B_0T[0,b_0-1],\\
 U_R&=E-W-T[0,B_0-1]-g_0[0,\ell_0-1].
\end{aligned}
\]

The first coarse ruler realizes every difference through \((a_0')^2\) by rounding up to a multiple of \(a_0'\). Thus \(U_0+V\) covers coarse differences through \(e_0(a_0')^2+v_*\), sufficient for the nearest integer \(j'\) to \(h/N\) for \(0<h<h_0\) once \(J\) is large. The three sums with \(V\) are direct. For \(U_0\) use the width \(2v_*<e_0\), for \(U_L\) use the spacing of \(V_*\) within a period and \(B_0T>v+3T+2N\), and for \(U_R\) use distinct labels modulo \(\tau\), the common width below \(N\) of \(F_\nu-W\), and the separation of the two coarse place values. Here differences with \(W\) are direct by the same exclusion as sums.

Take \(U=U_L\cup(2g_0+U_0)\cup U_{\rm main}\cup U_R\) with \(Y=3g_0+\max U_0+\theta,\ 0\le\theta<g_0\). The first groups have gaps at least \(g_0-v\) after adding \(V\) or \(v-V\). Uniformly in the phase,
\[
 \max U_0=(C_0+2)TJ+O(N\sqrt J),\quad
 \max U_{\rm main}\le T(J^2+(2C_0+1)J)+O(N\sqrt J)<E,
\]
\[
 \min U_R\ge E-\ell_0g_0\ge T(J^2-(2t+3)J)-g_0.
\]
Only a bounded number of final type-two blocks can approach \(U_R+[0,v]\) within \(2w\), by spacing \(TJ\). Modulo \(g_0\) these right marks lie in the projection of \([E-B_0T+1,E+v]\). Each candidate excludes only \(O(N)\) phases, while \(g_0\asymp N\sqrt J\). Pick an allowed integer phase. Both designs
\[
 A=U+V,\qquad B=U+(v-V)
\]
are direct and have endpoints \(0,d-1\). Their difference counts coincide by convolution since reflecting \(V\) preserves its ordered difference counts.

For small lags use the chosen coarse representation in \(U_0+V\). The low difference \(h-Nj'\) has size at most \(N/2\). If forbidden, for two \(F\) groups remove a multiple of \(D\) by offset choice, and for two \(G\) groups remove \(\pm3\). Otherwise shift a forbidden multiple of \(D\) by 3 or a forbidden \(\pm3\) by \(D\), using an available sign. The adjusted difference is allowed and has magnitude at most \(N/2+4D<0.55N\). This gives \(\gtrsim N\) pairs. For \(h>h_1\) the deficit \(d-1-h<\ell_0g_0\). The two end groups realize all deficits in
\[
 N[0,\ell_0g_0/N-1]+F+(3-G)+W+W,
\]
by the extreme-group inclusion and the successive place values \(12,\tau,B_0\tau,g_0/N\). Write the deficit as \(Nj'+b,\ 0\le b<N\). For \(j'=0\) or \(b\ge N/10\) use the sum bound at \(b\), and otherwise use the coarse index \(j'-1\) and the sum bound at \(N+b\). Distinct ordered low sums give distinct pairs for fixed offsets. This proves \(m_h\gtrsim\min(N,d-h)\). Also \(m_0(A)=|A|\gtrsim N\) by the mask size, where \(m_0(A)\) denotes lag-zero multiplicity.

The auxiliary marks lie in \(O(\sqrt J)\) intervals of width \(O(N)\), with all constants absolute. Together with the main blocks this gives \(|A|=O(NJ)\) and \(|A|^2/d=O(N)\). Same-type main differences lie in \(O(J)\) such intervals by the arithmetic progressions. Differences involving auxiliary marks lie in \(O(J^{3/2})\) such intervals. Remove all these intervals when selecting lags for the numerator. They contain at most \(O(NJ^{3/2}/p)\) multiples of \(p\) since \(p\mid N\).

## 4. Carry calculation and the numerator

At a middle lag write \(h\equiv a'+\Lambda\rho\bmod T\) with \(0\le\rho<H_0,\ 0\le a'<\Lambda\), and \(a'=a_0+Nk,\ 0\le a_0<N,\ 0\le k<60\). In the \(V_1\)-to-\(V_2\) orientation on the two main types the two equations are

\[
\begin{aligned}
 s+g-b-f+N(12i+j)&=a'+\Lambda e,\\
 x-y-21J'&\equiv\rho-e\pmod {H_0},
\end{aligned}
\tag{1}
\]
where \(s\in S,\ b\in R,\ f\in F,\ g\in G,\ i\in[0,4],\ j\in[0,11],\ x,y\in\mathcal P,\ J'\in[0,59]\). The twenty ordered nonzero differences of \(\mathcal P\) exhaust nonzero residues modulo 21. Thus the second equation is always soluble, uniquely when \(\rho-e\not\equiv0\bmod21\), because \(H_0=21\cdot60\).

If \(p\nmid h\), then \(p\nmid a'\). Some \(f,g\) give \(a'+f-g\notin C\bmod p\). Otherwise translation by \(a'\) would preserve \(C\bmod p\), forcing it to contain a nontrivial subgroup. This is impossible since \(C\subset[-3,4D]\) while every nontrivial subgroup of the cyclic group contains a residue in \([p/3,2p/3]\). For each of the \(\gtrsim p\) filler matches and each of \(K\) copies on the \(R\) side, the congruence modulo \(N\) uniquely fixes a copy on the \(S\) side. Reduction modulo \(\Lambda\) then fixes \(12i+j\), hence also the carry \(e\). After choosing a high solution the middle lift gives distinct pairs, by directness and the distinct lower \(R\) digits. Thus \(m_h\gtrsim pK=N\) in both designs. This count uses **all** \(K\) copies of each filler.

Now take \(p\mid h\), so \(p\mid a_0\). In (1) equality modulo \(p\) forces both digits to be special. Two fillers violate the cross exclusion, and a mixed match is excluded by the disjoint sum ranges in Section 2. Equality modulo \(p\) is then ordinary equality \(s_*+g=b_*+f\) inside the cell. The special choices are precisely the \(M-2\) values \(\xi\) in Section 2. For each \(\alpha\in[0,q-1]\) define

\[
 u=\left\lfloor(a_0+p\alpha)/N\right\rfloor\in\{0,1\},\qquad
 b=p\alpha+b_*,\qquad s=a_0+p\alpha-uN+s_* .
\]

The value \(s\) is valid since its cell base is a multiple of \(p\) in \([0,N-p]\), and this is the unique cell solving the equation modulo \(N\). The low difference is \(a_0-uN\). Consequently

\[
 12i+j=k+u+60e,\qquad e=-\lfloor(k+u)/60\rfloor .
\tag{2}
\]

In particular \(e=-1\) at \(k=59,\ u=1\), and is zero otherwise. This carry is needed for coverage and filtering even though it does not arise at the selected numerator lags.

Choose lags \(h\in[h_0,d/2]\) with \(\rho=48,\ k=2,\ p\mid a_0\) and remove the exceptional intervals of Section 3. Denote the surviving set by \(\mathcal E\). There are \(N/p\) choices per whole period. Since \(h_0=O(TJ)\) and \(d\asymp TJ^2\), there are at least \(c_1d/p\) original choices, and at most \(c_2d/(p\sqrt J)\) are removed. By one fixed lower threshold on \(J\) this leaves \(|\mathcal E|\gtrsim d/p\), all multiples of \(p\).

For these lags \(e=0,\ i=0,\ j=2+u\), and \((x,y,J')=(2,17,57)\) is the unique high solution. There are no other orientations. Indeed the bottom sum difference for any orientation belongs to \((-N,N)\). Two first groups leave this difference modulo \(12N\), incompatible with \(a'\in[2N,3N)\). Two second groups give a total low difference in \((-12N,60N)\), so \(e=0\), yet their high residue lies in \([-33,15]\bmod H_0\). A second-to-first pair has low difference in \((-12N,49N)\), again \(e=0\), while the required 6 modulo 21 does not belong to \(-(\mathcal P+\mathcal P)\). The order of the two main types in a positive cross difference is forced by their placement.

Each surviving lag therefore has exactly \(q(M-2)\) pairs. Every endpoint in \(A\) is isolated. On the first side it is a translate of a special \(R_*+F\) digit, and on the second a translate of a special \(S_*+G\) digit. Internal spacing, the margins to fillers and cell boundaries, and the exterior gaps from Section 3 exclude neighbors at distance one. This reasoning allows the change of \(j\) at \(u=1\) because the margins persist across successive \(N\)-digits.

## 5. Reflected windows and simultaneous filtering

For **each** middle lag divisible by \(p\), choose the larger class of copies with a common \(u\). Its size \(b_h\) is at least \(q/2\). Within this class use the common \((i,j,e)\) in (2) and choose a common solution of the high equation of (1). Write

\[
 A_1=\Lambda y,\quad B_1=\Lambda(21+6H_0)J',\quad
 B_2=\Lambda(x+6H_0(60+i')),\quad x_{i'}=x .
\]

For \(\xi=b_*-g=s_*-f\), ordinary endpoints in the two local blocks are

\[
\begin{aligned}
 (+)&\quad(A_1+B_1+p\alpha+b_*+f,\ 
             B_2+a'+\Lambda e+p\alpha+b_*+f),\\
 (-)&\quad(A_1+v-B_2-Nj+p\alpha+\xi,\ 
             v-B_1+a'+\Lambda e-Nj+p\alpha+\xi).
\end{aligned}
\tag{3}
\]

For the reflected formula exchange the two \(V\) components and subtract each from \(v\). The ordinary difference in both rows is \(B_2-A_1-B_1+a'+\Lambda e\), independent of \(\alpha,\xi\) in the class. Hence **one common pair of outer translations** works for the whole class. This step prevents the lift from destroying the consecutive runs or the spacing of the copies.

Center each reflected run at \(\xi=M/2\) and take offsets \(|i|<w_0=\lfloor M/4\rfloor\) inside \([3,M-2]\). Denote the resulting center pair by \(x_\alpha,y_\alpha=x_\alpha+h\). On the same side distinct centers differ by at least \(p\). Across sides the smallest separation of windows is at least \(h-p(q-1)-2(w_0-1)>1\), since \(p q=N/M^4\) and \(h\ge h_0\). All \(2b_h\) windows are independent under the normalized covariance \(\widetilde H=H/(1+r)\) by Gaussianity and the MA(1) property. No independence away from that covariance is being assumed.

Conjugate by alternating signs if necessary, so that the symbol of \(\widetilde H\) is \(1-(1-\eta)\cos\theta\). This transformation preserves the local estimation problem. Let \(Z\) be one observation, let \(\widehat t_j\) be the average of the lag-\(j\) products, and put

\[
 b_i=(1-|i|/w_0)_+,\qquad B_*'=\sum_i b_i^2=(2w_0^2+1)/(3w_0),\qquad
 c_s=(B_*')^{-1}\sum_i b_ib_{i+s}.
\]

Use the statistic

\[
 \frac1{b_h}\sum_{\alpha}
 \frac{(\sum_i b_i Z_{x_\alpha+i})(\sum_j b_j Z_{y_\alpha+j})}{B_*'}
 -\sum_{0<|s|<2w_0-1} c_s\widehat t_{h+s}.
\tag{4}
\]

The first term has expectation \(\sum_s c_st_{h+s}\) for every Toeplitz parameter and \(c_0=1\). Thus a **single** correction, after averaging the products, makes (4) unbiased. At \(\widetilde H\) each factor has variance \((1-\eta)/w_0+\eta B_*'=O(M^{-1})\). The normalized individual product has variance \(O(M^{-4})\) by independence, and the product average has variance \(O(1/(qM^4))\).

For \(0<|s|<2w_0-1<p\) all \(h+s\) are positive and below \(d\). If still middle, their multiplicities are \(\gtrsim N\) by the filler argument. Otherwise the margin estimates give the same bound since \(d-h_1>2N\). For distinct positive lags \(j\), the symmetric coefficient matrices of \(\widehat t_j\) are orthogonal in Frobenius inner product and have squared norm \(1/(2m_j)\). The Gaussian variance formula and \(\|\widetilde H\|_{\mathrm{op}}\le2\) bound the correction variance by \(4\sum_{s\ne0} c_s^2/m_{h+s}=O(M/N)\), as \(|c_s|\le1\). The two terms of (4) may be dependent. Using the squared triangle inequality gives a variance of order at most
\[
 \frac1{qM^4}+\frac M N .
\]

The margin estimates and (1) ensure completeness of both designs. Use ordinary product averages at every other lag. The contribution from all nonrare and margin lags to the sum of variances weighted by \(\omega_0=d,\ \omega_h=2(d-h)\) is \(O(d^2/N)\). At the far end use \((d-h)/\min(N,d-h)\le d/N\). There are at most \(d/p\) rare middle lags. Their contribution divided by \(d^2\) is bounded by
\[
 \frac C p\left(\frac1{qM^4}+\frac M N\right)\lesssim\frac1N,
\]
using \(N=pqM^4\) and \(p\asymp M\).

For every local covariance \(T'\), \(0\prec T'\preceq H\). For any symmetric quadratic coefficient matrix \(C'\), the variance \(2\operatorname{tr}(C'T'_BC'T'_B)\) is bounded above by that at \(H_B\), by tensor product order. At \(H_B\) the preceding variances are multiplied by \((1+r)^2\le4\). Averaging over \(n\) observations and using unbiasedness gives
\[
 \mathcal M_B\lesssim d^2/(nN).
\tag{5}
\]
Equivalently the single-observation bound at \(\widetilde H\) bounds \(F_B(\widetilde H)\) by the variational identity in v5. The direct argument for (5) needs only the explicit estimators.

## 6. The common prior and all integer budgets

At \(h\in\mathcal E\), the score derivative \(D_h\) is supported on isolated coordinates in \(A\). The sampled covariance \(H_A\) acts on these coordinates as \((1+r)I\), and \(\|D_h\|_F^2=2q(M-2)\). Therefore
\[
 J_A(H)_{hh}=q(M-2)/(1+r)^2.
\]

Apply the progression-prior lemma of the minimax draft with step \(p\) and dimension \(s_0=\lceil d/p\rceil\le2d/p\). To spell out the dependence on \(q\), the perturbation coordinates at \(0,p,\ldots,(s_0-1)p\) are \(\Psi u\), where \(\Psi_{ij}=s_0^{-1}\cos(i(j+1/2)\pi/s_0)\) and the independent \(u_j\) have cosine-squared densities on \([-r/4,r/4]\). The perturbation rearranges into copies of the same Toeplitz block or a leading principal submatrix. Its norm is at most \(r/4\) by the positive cosine resolution of the identity. Center it at \(H-rI/4\). The resulting covariance lies between \(H/2\) and \(H\), and in the operator ball. The data information on these coordinates is at most four times the corresponding principal submatrix at \(H\). The prior information is at most \(32\pi^2s_0/r^2\) times the identity. The van Trees inequality on this **single common prior**, retaining only \(h\in\mathcal E\), yields
\[
 \mathcal M_A\ \ge\
 \sum_{h\in\mathcal E}\frac{\omega_h}{4nJ_A(H)_{hh}+32\pi^2s_0/r^2}
 \ \gtrsim\ \frac{d^2}{n p q M+d/r^2},
\tag{6}
\]
since \(\omega_h\ge d\). The step stays \(p\) even for \(q\) large. Dividing (6) by (5) gives
\[
 \mathcal R\gtrsim\frac{N}{pqM+L}
 \asymp\min\{M^3,N/L\}.
\tag{7}
\]

All fixed thresholds for the high template, auxiliary mask, spacing, phase and surviving lag count can be met by requiring \(M\ge M_0\) and \(d\ge C_*N\) with absolute constants. In detail choose a single integer \(J_0>t^2+K_0t\) large enough for the inequalities above. Testing \(tJ_0+1\) in the defining lower inequality suffices once
\[
 C_*\ge \tau\big((tJ_0+1)^2+K_0(tJ_0+1)\big)+29031435 .
\]
Increase \(C_*\ge1\) to cover also \(|A|^2/d\le C_*N\). No step requires \(J\to\infty\) at \(d=Q\).

Choose a fixed \(0<c_*\le1\) with \(1200C_*c_*^5\le1\). For sufficiently large \(X\), take
\[
 M=10\lfloor c_*X/10\rfloor,\qquad
 q=\left\lfloor\frac{Q}{C_*pM^4}\right\rfloor.
\]
Then \(M\asymp X,\ \eta M^2\le1\), and \(pM^4\le1200M^5\le Q/C_*\). Thus \(q\ge1\) and
\[
 Q/(2C_*)\le N=pqM^4\le Q/C_*\le d/C_*.
\]
The lower inequality uses \(\lfloor y\rfloor\ge y/2\) for every real \(y\ge1\). This closes the budget simultaneously for real \(Q\) and integer \(d\). Equation (7) and \(\mathcal R\ge1\) imply the proposition since \(X^3=\min(Q^{3/5},\eta^{-3/2})\). For bounded \(X\) the claimed right side is bounded by an absolute constant. One sufficiently large fixed \(M\) and \(q=1\) give feasible complete designs for all sufficiently large \(Q\le d\), independently of the covariance, so here the identical-design ratio one suffices. The condition \(\eta M^2\le1\) is used only in the filtering estimate.

## 7. Adversarial checks

* The one-copy zero-carry argument breaks for \(q>1\). Taking \(q=2,\ a_0=N-p,\ \alpha=1,\ k=59\) gives \(u=1,\ e=-1,\ i=j=0\). Forcing \(e=0\) would require \(12i+j=60\). Formula (2) repairs this specific failure. At \(k=2\), forcing \(j=2\) for every copy also fails when \(u=1\).
* Distinct values of \(u\) need not share outer translations. Within one class (3) enforces literal equality of the local differences. This is why the proof keeps at least half the copies.
* Keeping only \(M^4\) filler copies would lose the factor \(q\) at ordinary lags. All \(K\) filler copies are used. Neither the rare-lag correction nor the auxiliary probability union bound incurs a further factor \(q\).
* An exact integer spot check used \(M\in\{10,20,30\},\ q\in\{1,2,3,7,19\}\), all \(k\in[0,59]\), \(\rho\in\{0,20,21,48,1259\}\) and \(a_0/p\) in the distinct valid entries of \(\{0,1,K-q,K-q+1,K-1\}\). Enumerate \(R_*+F\) and \(S_*+G\), match equal sums, solve the high equation by enumerating \(x,y,J'\), then compare the two unlifted differences before and after reflection with \(B_2-A_1-B_1+a'+\Lambda e\). The 19,800 lag cases included 450 copy instances with \(e=-1\), and all 2,527,200 special-pair comparisons agreed. High positions and differences were measured in units of \(p\) after canceling the special offsets. These checks cover the carry and local-window identities only. Mask existence and the full outer layout use the arguments above.
