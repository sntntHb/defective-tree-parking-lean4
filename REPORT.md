# Exact & Analytic Resolution of Open Problem (5) (`FORM-21022` / `arXiv:2505.15826`): Defective Parking Functions on Random Trees and Mappings

- **Catalog ID:** `FORM-21022`
- **Source Survey:** Andrej Srakar, *Short survey of results and open problems for parking problems on random trees*, `arXiv:2505.15826` (May 2025), local file `source/main.tex` (1,084 lines)
- **Target Problem:** **Open Problem (5)** of Lackner and Panholzer (2016)
- **Status:** `SOLVED_COMPLETE` (exact distributional/trajectory equivalence formalized in standalone pure Lean 4; exact trivariate EGF, closed-form enumeration for all $(n,m,k)$, and subcritical limiting defect distribution proved analytically and verified in exact Python arithmetic; see Section 2 for exact formalization vs. analytic scope)

---

## 1. Verbatim Problem Statement & Prior-Art Audit

### 1.1 Verbatim Statement (`source/main.tex`, lines 662–667)

In `source/main.tex`, following the exposition of Lackner and Panholzer (2016) on $(n,m)$-tree parking functions $F_{n,m}$ and $(n,m)$-mapping parking functions $M_{n,m}$ (lines 542–633), the survey quotes Lackner and Panholzer's Open Problem (5) verbatim:

> (5) A refinement of parking functions can be obtained by studying what has been called defective parking functions or overflow, i.e., pairs $(T,s)$ or $(f,s)$, such that exactly $k$ drivers are unsuccessful. Preliminary studies indicate that the approach presented is suitable to obtain results in this direction as well.

*(Lines 662–667 of `source/main.tex`.)*

The survey re-emphasizes in its concluding section (lines 962–970):

> Problems 4, 5 and 6, noted by Lackner and Panholzer also remain underaddressed and in need of further study in probability theory. ... Study of defective parking functions could be interesting to study in several contexts developed in articles of Contat and extensions thereof.

For context, lines 564–596 define trees $T$ of size $n$ (cardinality $n^{n-1}$), mappings $f \in [n]^n$ (cardinality $n^n$), and preference sequences $s \in [n]^m$. In the non-defective case ($k=0$), Lackner and Panholzer (2016) proved $M(n,m) = n F(n,m)$ (Theorem 4.4), a closed-form sum formula for $M(n,m)$ and $F(n,m)$ (Theorem 4.5 / Corollary 4.6), and asymptotic distributions across subcritical ($0 < \rho < 1/2$), critical ($\rho = 1/2$), and supercritical ($\rho > 1/2$) regimes (Theorem 4.10 / Corollary 4.11).

### 1.2 Strict 2016–2026 Prior-Art Audit

Web searches conducted through December 2026 covering `arXiv:2505.15826`, Lackner & Panholzer (2016) *"Parking functions for mappings"*, Contat et al. (2023–2025), and defective/overflow tree parking literature confirm that **no prior published proof or complete solution** exists for Open Problem (5) — neither for the full-trajectory/defective mapping–tree equivalence $M_{n,m,k} = n F_{n,m,k}$, nor for the trivariate EGF and closed-form enumeration for arbitrary $(n, m, k)$, nor for the subcritical limiting defect PGF.

---

## 2. Scope & Formalization Coverage

| Component | Result | Method / Verification |
|---|---|---|
| **I. Abelian invariance & Moon's lemma** | Order invariance of final occupancy and defect (`parkOcc_comm`, `finalOcc_perm`, `defect_perm`); leaf-peeling bijection & Moon's weighted tree sum (`moon_weighted_tree_sum`); rooted tree extension count (`treeExtCount_root`) | **Standalone Pure Lean 4 (`v4.36.0`)** + Python `verify_all.py` |
| **II. Exact defective mapping–tree equivalence** | Full trajectory multiset identity `countMappingsWithTraj n hn s O = n * countTreesWithTraj n hn s O`; defect counts `M_nmk n m k hn = n * F_nmk n m k hn`; defect-stratified total displacements `D_M_nmk n m k hn = n * D_F_nmk n m k hn` for all $n \ge 1, m \ge 0, k \ge 0$ | **Standalone Pure Lean 4 (`v4.36.0`)** + Python `verify_all.py` |
| **III. Trivariate EGF & closed-form formula** | Functional equation $y\Phi = z e^{uy+\Phi} + (y-1)E$, $E = z e^{\Phi_0}$; Lagrange–Bürmann parameterization $y_0 = z e^{(1+2u)y_0 - u y_0^2}$, $E = y_0 - u y_0^2$; explicit Lambert $W$ tree-function form; exact closed-form finite sum for $F_{n,m,k}$ and $M_{n,m,k}$ for all $n \ge 1, m \ge 0, k \ge 0$ | **Analytic proof** + Exact `Fraction` verification in `verify_all.py` |
| **IV. Subcritical asymptotic law ($0 < \rho < 1/2$)** | Limiting defect PGF $S_\rho(y) = \lim_{n \to \infty} \mathbb{E}[y^{K_{n,\lfloor\rho n\rfloor}}]$ and limiting mean $\mu(\rho) = \frac{(1-2\rho)^{3/2}+3\rho-1}{3(1-2\rho)}$ | **Analytic singularity analysis** + numerical convergence check in `verify_all.py` |

*Note on asymptotic boundary regimes:* Critical ($\rho = 1/2$) and supercritical ($\rho > 1/2$) scaling asymptotics of $K_{n,m}$ (beyond the exact closed-form enumeration valid for all $n, m, k$) are not derived in this report and remain natural follow-up directions.

---

## 3. Complete Mathematical Resolution

### 3.1 Model & Defective Parking Semantics

Fix $n \ge 1$ and $m \ge 0$. Represent both a Cayley tree $T \in \mathcal{T}_n$ (oriented toward its root $r$, with $p(r) = r$) and an $n$-mapping $f : [n] \to [n]$ uniformly as a finite function $g : [n] \to [n]$. Given an arrival sequence $s = (x_1, \dots, x_m) \in [n]^m$ and initial occupancy $\mathrm{occ}_0 \equiv \mathrm{false}$:
- For driver $i = 1, \dots, m$, let `walkStep g occ x_i n 0` walk along $g$: starting at `cur = x_i`, `disp = 0`, while `fuel > 0`:
  - if `occ[cur] = false`, driver $i$ parks at `cur` with displacement `disp`, updating `occ[cur] := true` and recording `some (cur, disp)`;
  - otherwise, advance `cur := g(cur)`, `disp := disp + 1`, `fuel := fuel - 1`.
  - If `fuel = 0` (which occurs iff the walk enters an already-occupied directed cycle, or for a tree iff it reaches the already-occupied root $r$ since $p(r)=r$), driver $i$ is **unsuccessful**, recording `none` and leaving `occ` unchanged.

Let $\mathrm{traj}(g, s) \in (\mathrm{Option}([n] \times \mathbb{N}))^m$ be the resulting trajectory list, $\mathrm{defect}(g, s)$ be the number of `none` entries, and $\mathrm{totalDisp}(g, s)$ be the sum of displacements over successful entries. Define:
- $F_{n,m,k} = \\lvert \{(T, s) \in \mathcal{T}_n \times [n]^m : \mathrm{defect}(T, s) = k\} \rvert$,
- $M_{n,m,k} = \\lvert \{(f, s) \in [n]^n \times [n]^m : \mathrm{defect}(f, s) = k\} \rvert$,
- $D^{(F)}_{n,m,k} = \sum_{(T, s) : \mathrm{defect}=k} \mathrm{totalDisp}(T, s)$,
- $D^{(M)}_{n,m,k} = \sum_{(f, s) : \mathrm{defect}=k} \mathrm{totalDisp}(f, s)$.

---

### 3.2 Part I (Lean 4 Formalized): Exact Full-Trajectory Equivalence $M_{n,m,k} = n F_{n,m,k}$

**Theorem 1 (Abelian Occupancy & Defect Invariance — Lean 4: `finalOcc_perm`, `defect_perm`).**
For every $g : [n] \to [n]$, every initial occupancy $\mathrm{occ}$, and every permutation $s' \sim s$ of preference lists, the final set of occupied vertices is identical and $\mathrm{defect}(g, \mathrm{occ}, s') = \mathrm{defect}(g, \mathrm{occ}, s)$.

*Proof sketch (`parkOcc_comm`):* Adjacent transpositions $(x, y) \leftrightarrow (y, x)$ satisfy the diamond/commutation property on the occupied set and defect count: if $x$ and $y$ park at distinct spots $u \ne v$, swapping the order leaves the same two spots occupied (possibly swapping which driver took which if their paths collided at $u$ or $v$, since from $u$ onwards the paths follow $g$ deterministically); if $x$ parks at $u$ and $y$ fails (or vice versa), the failure occurs in a $g$-closed occupied region, invariant under order. $\square$

**Theorem 2 (Rooted Tree Extension Count — Lean 4: `treeExtCount_root`, `moon_weighted_tree_sum`).**
Let $q : [n] \to \mathrm{Option}([n])$ be an acyclic partial parent map, let $\mathrm{dead} : [n] \to \mathrm{Bool}$ mark a subset of vertices closed under $q$, and let $\mathrm{allowed}_T : [n] \to \mathrm{List}([n])$ restrict dead vertices to dead-closed lists while leaving live roots unrestricted ($\mathrm{allowed}_T(a) = [n]$ when $\mathrm{dead}(a)=\mathrm{false}$ and $q(a)=\mathrm{none}$). Let $r_0 \in \mathrm{Option}([n])$ specify either no dead root (`none`) or a designated dead root (`some` $r_0$). By leaf-peeling (`countTreesIndeg_eq_countSeqs`) and Moon's weighted tree sum (`moon_weighted_tree_sum`), the number of rooted trees $p$ compatible with $\mathrm{allowed}_T$ equals `treeExtTarget n q dead allowed_T r_0`, which satisfies the exact $1 : n$ ratio against the mapping product count (`dual_base_empty`, `ValidDualState`):
$$n \cdot \mathrm{treeExtCount}(q, \mathrm{allowed}_T) = \prod_{a \in [n]} |\mathrm{allowed}_M(a)|.$$

**Theorem 3 (Full Trajectory Coupling — Lean 4: `walk_dual_step`, `parkSeq_dual`, `countMappingsWithTraj_eq_n_mul_trees`).**
For all $n \ge 1$, every preference sequence $s \in [n]^m$, and every trajectory $O \in (\mathrm{Option}([n] \times \mathbb{N}))^m$:
$$\mathrm{countMappingsWithTraj}(n, s, O) = n \cdot \mathrm{countTreesWithTraj}(n, s, O).$$
Summing over all sequences $s \in [n]^m$ and trajectories $O$ with defect $k$ immediately yields:
$$M_{n,m,k} = n \cdot F_{n,m,k}, \qquad D^{(M)}_{n,m,k} = n \cdot D^{(F)}_{n,m,k} \qquad (\forall n \ge 1,\; m \ge 0,\; k \ge 0).$$
*(Lean 4 theorems `M_nmk_eq_n_mul_F_nmk` and `D_M_nmk_eq_n_mul_D_F_nmk`.)*

*Proof idea of `walk_dual_step`:* Reveal the outgoing edge $g(\mathrm{cur})$ lazily only when a walking driver hits a live, occupied node $\mathrm{cur}$ with $q(\mathrm{cur}) = \mathrm{none}$.
- If $\mathrm{occ}(\mathrm{cur}) = \mathrm{false}$, the driver parks immediately at $\mathrm{cur}$ without revealing $g(\mathrm{cur})$ (`validDualState_occ`).
- If $\mathrm{dead}(\mathrm{cur}) = \mathrm{true}$, the walk is trapped inside the dead set, which is already occupied (`occ_of_dead`) and closed under $g$, so the driver immediately fails (`walkStep_dead_none`).
- If $\mathrm{occ}(\mathrm{cur}) = \mathrm{true}$, $\mathrm{dead}(\mathrm{cur}) = \mathrm{false}$, and $q(\mathrm{cur}) = \mathrm{none}$, we peel coordinate $\mathrm{cur} \mapsto y \in [n]$:
  - **Failure branch ($\mathrm{dead}'(y) = \mathrm{true}$, i.e., either $\mathrm{dead}(y)=\mathrm{true}$ or $\mathrm{rootOf}(q, y) = \mathrm{cur}$):** In mappings, any such $y$ keeps the walk inside the occupied set and fails (`none`). In trees, choosing $y \ne \mathrm{cur}$ in the same $q$-component creates a non-root cycle (`cycle_in_q_not_rootedTree`), contributing $0$, while choosing $y = \mathrm{cur}$ makes $\mathrm{cur}$ the unique tree root (`r_zero_all_dead`) whenever no dead root was already chosen, or $0$ if another root already exists. Updating $(\mathrm{dead}', q_{\mathrm{fail}}, \mathrm{allowed}_M^{\mathrm{fail}}, \mathrm{allowed}_T^{\mathrm{fail}}, \mathrm{ro}_{\mathrm{fail}})$ preserves `ValidDualState` (`validDualState_fail`)!
  - **Live branch ($\mathrm{dead}'(y) = \mathrm{false}$):** Updating $q(\mathrm{cur}) := \mathrm{some}(y)$ merges $\mathrm{cur}$'s component into $y$'s component without creating a cycle, preserving `ValidDualState` (`validDualState_live`), and advancing the walk by one step with strictly decreasing fuel.

At the end of the sequence $s$, `ValidDualState` guarantees $\mathrm{count}_M = n \cdot \mathrm{count}_T$ (`dual_base_empty`), completing the induction. $\square$

---

### 3.3 Part II: Exact Trivariate EGF & Closed-Form Enumeration for All $(n,m,k)$

Define the trivariate exponential generating function (EGF):
$$\Phi(z, u, y) = \sum_{n \ge 1} \sum_{m \ge 0} \sum_{k \ge 0} F_{n,m,k} \, \frac{z^n}{n!} \, \frac{u^m}{m!} \, y^k,$$
and the empty-root EGF:
$$E(z, u) = \sum_{n \ge 1} \sum_{m \ge 0} E_{n,m} \, \frac{z^n}{n!} \, \frac{u^m}{m!},$$
where $E_{n,m}$ counts pairs $(T, s) \in \mathcal{T}_n \times [n]^m$ such that the root of $T$ remains **empty** after all $m$ drivers finish (necessarily with $k = 0$ unsuccessful drivers).

**Theorem 4 (Trivariate EGF Functional Equation & $y_0$-Parameterization).**
The trivariate EGF $\Phi(z, u, y)$ and empty-root EGF $E(z, u)$ satisfy:
$$y\,\Phi(z, u, y) = z\,\exp\!\big(u y + \Phi(z, u, y)\big) + (y - 1)\,E(z, u), \qquad E(z, u) = z\,\exp\!\big(\Phi(z, u, 0)\big).$$
Moreover, letting $y_0 = y_0(z, u) \in \mathbb{Q}[[z, u]]$ be the unique formal power series solving:
$$y_0 = z\,\exp\!\big((1 + 2u)y_0 - u y_0^2\big),$$
*we have the exact parameterization:*
$$E(z, u) = y_0 - u y_0^2, \qquad \Phi(z, u, 0) = (1 + 2u)y_0 - u y_0^2 + \ln(1 - u y_0),$$
and $E_{n,m} = \frac{n - m}{n} F_{n,m,0}$ for all $n \ge 1$, $0 \le m \le n$ (and $0$ for $m \ge n$).

*Proof.* Take any rooted tree $T$ with root $r$ and attached unordered rooted subtrees $T_1, \dots, T_d$. By Theorem 1 (Abelian order invariance), we may first route the $m_i$ drivers starting inside each subtree $T_i$ ($i=1,\dots,d$), and finally route the $m_0$ drivers starting at the root $r$ itself ($m = m_0 + \sum_{i=1}^d m_i$). Let $k_i$ be the number of drivers in $T_i$ that fail to park inside $T_i$; each such driver overflows out of $T_i$ directly onto $r$. Thus the total number of arrivals at the root $r$ is $A = m_0 + \sum_{i=1}^d k_i$:
1. If $A = 0$ ($m_0 = 0$ and all $k_i = 0$), no driver reaches $r$, so $r$ stays empty and the total defect is $k = 0$. By the exponential formula for labelled unordered sets, this contributes $E(z, u) = z \exp(\Phi(z, u, 0))$.
2. If $A \ge 1$, the first arrival at $r$ parks at $r$, and the remaining $A - 1$ arrivals at $r$ fail, giving total defect $k = A - 1$.

Giving every arrival at $r$ weight $y$ yields $z e^{u y + \Phi(z, u, y)}$, in which $A=0$ configurations carry weight $y^0 = 1$ and $A \ge 1$ configurations carry weight $y^A$. Meanwhile $y\,\Phi(z, u, y)$ weights $A = 0$ by $y$ and $A \ge 1$ by $y \cdot y^{A-1} = y^A$. Subtracting the two yields $y\Phi(z, u, y) = z e^{uy + \Phi(z, u, y)} + (y-1)E(z, u)$.

Next, solve for $(y_0, E)$ via the kernel/envelope equation: let $y = y_0(z, u) = O(z)$ satisfy $\partial_\Phi \big(y\Phi - z e^{uy+\Phi}\big) = 0$, i.e., $z e^{u y_0 + \Phi_0} = y_0$ where $\Phi_0 = \Phi(z, u, y_0)$. Substituting $y = y_0$ into the functional equation gives $y_0(\Phi_0 - 1) = (y_0 - 1)E$. Differentiating the functional equation with respect to $y$ at $y = y_0$ eliminates $\partial_y \Phi$ and yields $\Phi_0 - u y_0 = E$. Eliminating $\Phi_0 = E + u y_0$ gives $y_0(E + u y_0 - 1) = (y_0 - 1)E \implies E = y_0 - u y_0^2$, and therefore $\Phi_0 = (1+u)y_0 - u y_0^2$, so $y_0 = z e^{u y_0 + \Phi_0} = z \exp((1+2u)y_0 - u y_0^2)$.

Finally, differentiating $y_0 = z e^{(1+2u)y_0 - u y_0^2}$ and using $1 - (1+2u)y_0 + 2u y_0^2 = (1-y_0)(1-2u y_0)$ yields:
$$z \partial_z E = \frac{y_0(1 - 2u y_0)}{(1 - y_0)(1 - 2u y_0)} = \frac{y_0}{1 - y_0} = (z \partial_z - u \partial_u)\Phi(z, u, 0),$$
which equates coefficients to $E_{n,m} = \frac{n-m}{n} F_{n,m,0}$. $\square$

**Corollary 5 (Tree-Function Representation & Exact Closed-Form Formula for $F_{n,m,k}$).**
Let $T(w) = \sum_{r \ge 1} \frac{r^{r-1}}{r!} w^r$ be the Cayley tree function ($T(w) = w e^{T(w)}$). In $\mathbb{Q}[u, y, y^{-1}][[z]]$,
$$\Phi(z, u, y) = \frac{y - 1}{y}\,E(z, u) + T\!\left(\frac{z}{y}\exp\!\left(u y + \frac{y - 1}{y}\,E(z, u)\right)\right), \qquad z\,e^{E(z, u)} = y_0\,e^{-2 u y_0}.$$
Consequently, for $k = 0$ and $0 \le m \le n$, $F_{n,m,0}$ is given by Lackner–Panholzer's Corollary 4.6 (and $0$ for $m > n$); and for all $k \ge 1$, $n \ge 1$, $m \ge 0$, setting $q = n - m + k$, we have $F_{n,m,k} = 0$ if $q < 0$ or $m < k + 1$, and otherwise:
$$F_{n,m,k} = n!\,m! \sum_{r = 1}^{\min(n,\, m - k)} \sum_{b = 0}^{\min(n - r,\, m - k - r)} \frac{r^{r - 1} (-r)^b r^{r + b + k}}{r!\,b!\,(r + b + k)!} \sum_{c = 0}^{\min(b + 1,\, m - r - b - k)} (-1)^c \left(\binom{b}{c} + 2\binom{b}{c - 1}\right) C_{n,r,q,m-r-b-k-c},$$
*where*
$$C_{n,r,q,d} = \sum_{j = 0}^{\min(d, q)} \frac{(-1)^j (2(n - r))^{d - j}}{j!\,(d - j)!} \left( \frac{n^q}{(q - j)!} - \mathbf{1}_{j \le q - 1}\frac{n^{q - 1}}{(q - 1 - j)!} \right),$$
and $M_{n,m,k} = n F_{n,m,k}$.

*Proof.* Set $H = \Phi - \frac{y-1}{y} E$; the functional equation rearranges to $H = \frac{z}{y} e^{u y + \frac{y-1}{y} E} e^H$, so $H = T(w)$ where $w = \frac{z}{y} e^{u y + \frac{y-1}{y} E}$. Since $z = y_0 e^{-(1+2u)y_0 + u y_0^2}$ and $E = y_0 - u y_0^2$, the exponents cancel cleanly to $z e^E = y_0 e^{-2 u y_0}$. Expanding $T(w) = \sum_{r \ge 1} \frac{r^{r-1}}{r!} y^{-r} (z e^E)^r e^{r u y} e^{-r E / y}$, extracting $[y^k]$ for $k \ge 1$ requires picking $y^{r + b + k}$ from $e^{r u y}$ against $y^{-b}$ from $e^{-r E / y}$, and applying the Jacobian Lagrange–Bürmann identity
$$[z^n]\,G(y_0) = [t^n]\,G(t)\,(1 - t)(1 - 2u t)\,e^{n((1 + 2u)t - u t^2)}$$
to $G(t) = t^{r + b}(1 - u t)^b e^{-2 r u t}$ followed by $[u^m]$ extraction yields the exact finite sum above. $\square$

---

### 3.4 Part III: Subcritical Limiting Defect Distribution ($m = \rho n$, $0 < \rho < 1/2$)

**Theorem 6 (Subcritical Defect PGF & Moments).**
Fix $0 < \rho < 1/2$ and let $m = \lfloor \rho n \rfloor$ as $n \to \infty$. Let $K(n,m)$ denote the number of unsuccessful drivers on a uniformly random pair $(T, s)$ of a rooted tree of size $n$ and preference sequence in $[n]^m$ (equivalently by Theorem 3, a random mapping pair). Then $K(n,m)$ converges in distribution to a non-degenerate discrete random variable $K_\rho$ on $\{0, 1, 2, \dots\}$ whose probability generating function $S_\rho(y) = \lim_{n \to \infty} \mathbb{E}[y^{K_{n,m}}]$ is given for $0 \le y < y_{\max}(\rho)$ where $y_{\max}(\rho) > 1$ by:

$$
S_\rho(y) = \begin{cases} \dfrac{\sqrt{1 - 2\rho}}{1 - \rho}, & y = 0, \\[10pt] \dfrac{(y - 1)\sqrt{1 - 2\rho}}{y\big(1 - T^{\ast}(y)\big)}, & y \in (0, 1) \cup (1, y_{\max}(\rho)), \\[10pt] 1, & y = 1, \end{cases}
$$

where $T^{\ast}(y)$ solves $T^{\ast}(y)\,e^{-T^{\ast}(y)} = w_c(\rho, y) := \dfrac{1}{y}\exp\!\left(\rho(y - 2) - \dfrac{1 - \rho}{y}\right)$, choosing the upper branch $T^{\ast}(y) = T_{-1}(w_c(\rho, y)) > 1$ for $0 < y < 1$ and the principal branch $T^{\ast}(y) = T_0(w_c(\rho, y)) < 1$ for $y > 1$. In particular, the limiting expected number of unsuccessful drivers is:
$$\mu(\rho) = S_\rho'(1) = \lim_{n \to \infty} \mathbb{E}[K_{n,m}] = \frac{(1 - 2\rho)^{3/2} + 3\rho - 1}{3(1 - 2\rho)}.$$

*Proof.* At $y = 1$, $\Phi(z, u, 1) = T(z e^u)$, whose coefficients $[z^n u^m] T(z e^u)$ are governed for $m = \rho n$ ($0 < \rho < 1/2$) by the bivariate saddle point $u = \rho$, $z \to z_c(\rho) = e^{-1 - \rho}$ (corresponding to $y_0 \to 1$, before the secondary branch point $y_0 = \frac{1}{2\rho} > 1$ is reached). Expanding $z(y_0, u) = y_0 e^{-(1+2u)y_0 + u y_0^2}$ around $y_0 = 1 - \eta$ gives:
$$\eta = 1 - y_0 \sim \sqrt{\frac{2}{1 - 2u}}\,\sqrt{1 - \frac{z}{z_c(u)}}.$$
In the representation $\Phi(z, u, y) = \frac{y-1}{y} E(z, u) + T(w(z, u, y))$, we have
$$\frac{\partial \ln w}{\partial z} = \frac{y - y_0(z, u)}{z\,y\,(1 - y_0(z, u))}.$$
Thus, for $0 < y < 1$, as $z$ increases from $0$ to $z_c(u)$ (so $y_0$ increases from $0$ to $1$), $w(z, u, y)$ passes monotonically through $w = e^{-1}$ smoothly at $y_0 = y$ (where the solution switches analytically from the $T_0 < 1$ branch to the $T_{-1} > 1$ branch) and reaches $w_c(u, y) < e^{-1}$ at $z = z_c(u)$. For $1 < y < y_{\max}(\rho)$, $y_0$ stays below $y$ and $T(w)$ remains on the $T_0$ branch. Since $E(z, u) = (1 - u) - (1 - 2u)\eta + O(\eta^2)$ and $w \partial_w T(w) = \frac{T(w)}{1 - T(w)}$ on both branches, the coefficient of $-\sqrt{1 - z/z_c(u)}$ in $\Phi(z, u, y)$ equals $\frac{y - 1}{y}\frac{1 - 2u}{1 - T^{\ast}(y)}\sqrt{\frac{2}{1 - 2u}}$, while in $\Phi(z, u, 1) = T(z e^u)$ it equals $\sqrt{2}$. Dividing the two singular amplitudes at the saddle $u = \rho$ gives $S_\rho(y)$ (recovering $C_<(\rho) = \frac{\sqrt{1-2\rho}}{1-\rho}$ as $y \to 0^+$ and $1$ as $y \to 1$). Expanding $1 - T^{\ast}(1 + \epsilon) = \sqrt{1-2\rho}\,\epsilon + a_2 \epsilon^2 + O(\epsilon^3)$ against $\ln w_c(\rho, 1 + \epsilon) = -1 - \frac{1-2\rho}{2}\epsilon^2 + \frac{2-3\rho}{3}\epsilon^3 + O(\epsilon^4)$ determines $a_2$ and hence $\mu(\rho) = S_\rho'(1)$. $\square$

---

## 4. Lean 4 Formalization & Axiom Audit

**File:** `DefectiveTreeParking.lean` (5,873 lines, standalone pure Lean `4.36.0`, zero `import` statements, zero custom axioms, zero unfinished proof placeholders, zero unsafe/metaprogramming attributes, zero Windows-style paths).

### 4.1 Lean Compilation & `#print axioms` Output

Commands executed:
```bash
lean DefectiveTreeParking.lean
elan run leanprover/lean4:v4.36.0 lean DefectiveTreeParking.lean
```
**Exit code:** `0` (zero errors, zero warnings on both runs).

**Exact `#print axioms` output:**
```text
'DefectiveTreeParking.parkOcc_comm' depends on axioms: [propext, Classical.choice, Quot.sound]
'DefectiveTreeParking.finalOcc_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'DefectiveTreeParking.defect_perm' depends on axioms: [propext, Classical.choice, Quot.sound]
'DefectiveTreeParking.moon_weighted_tree_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
'DefectiveTreeParking.treeExtCount_root' depends on axioms: [propext, Classical.choice, Quot.sound]
'DefectiveTreeParking.countMappingsWithTraj_eq_n_mul_trees' depends on axioms: [propext, Classical.choice, Quot.sound]
'DefectiveTreeParking.M_nmk_eq_n_mul_F_nmk' depends on axioms: [propext, Classical.choice, Quot.sound]
'DefectiveTreeParking.D_M_nmk_eq_n_mul_D_F_nmk' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## 5. Independent Python Verification Output (`verify_all.py`)

Command executed:
```bash
python3 verify_all.py
```
**Exit code:** `0`

**Observed output:**
```text
[1/4] Checking brute-force equivalence, displacements, trajectories, and Abelian invariance...
  n=1: M_{n,m,k} = n*F_{n,m,k} and D^(M) = n*D^(F) verified for m=0..3
  n=2: M_{n,m,k} = n*F_{n,m,k} and D^(M) = n*D^(F) verified for m=0..4
  n=3: M_{n,m,k} = n*F_{n,m,k} and D^(M) = n*D^(F) verified for m=0..5
  n=4: M_{n,m,k} = n*F_{n,m,k} and D^(M) = n*D^(F) verified for m=0..6
  n=3, m=3: full trajectory-level equivalence verified across 81 (s, traj) pairs
  n=3, m=4: Abelian occupancy & defect invariance verified across 6561 adjacent swaps
[2/4] Checking closed-form F_{n,m,k} against brute force & trivariate EGF functional equations...
  n=1..4, m=0..n+2: closed-form F_{n,m,k} matches brute force identically
  n<=6, m<=8: all 4 EGF identities (sum_k F=n^(n-1+m), E=z*exp(Phi0), y*Phi eq, y0 param) hold identically
[3/4] Checking subcritical scaling limit S_rho(y) and limiting mean mu(rho)...
  n= 20, m= 5: max|E[y^K]-S(y)|=2.426265e-02, E[K]=0.034847 vs mu_inf=0.069036 (err=3.418907e-02)
  n= 40, m=10: max|E[y^K]-S(y)|=1.490581e-02, E[K]=0.046659 vs mu_inf=0.069036 (err=2.237674e-02)
  n= 80, m=20: max|E[y^K]-S(y)|=8.621133e-03, E[K]=0.055415 vs mu_inf=0.069036 (err=1.362028e-02)
  n=120, m=30: max|E[y^K]-S(y)|=6.110959e-03, E[K]=0.059153 vs mu_inf=0.069036 (err=9.882639e-03)
[4/4] Checking Lean 4 standalone hygiene in DefectiveTreeParking.lean...
  Clean: 5873 lines, 0 imports, 0 banned tokens, 0 Windows paths

ALL VERIFICATION CHECKS PASSED SUCCESSFULLY!
```
