# Pilot notes on the potential

These are the original exploratory notes from problem selection, preserved
to explain [the probe](code/probe.py). They describe the questions we
started with. The [research record](RESEARCH.md) tracks their resolution
and the [paper](paper/main.pdf) gives the proof.

## From requests to hole costs

Number the sites 0, 1 and 2. The **hole** is the unoccupied site.
For distinct $i,j,k$, set $w_i=(d_{ij}+d_{ik}-d_{jk})/2$. Then
$d_{ij}=w_i+w_j$ for distinct sites. The triangle inequalities make the
weights nonnegative. One weight can vanish on a line.

A move of the hole from $i$ to $j$ moves a server from $j$ to $i$.
Charge $w_i$ for changing holes and zero for staying put. The metric cost
is twice the charge plus $w_j-w_i$. Over a whole trace the difference is
an endpoint term. In the pilot we check the metric inequality directly.

A policy has a deterministic state $s$ updated by the requests and a
distribution $p(s)$ over holes. On a request $r$ with next state $t$,
require $p_r(t)=0$ and $p_j(t)≥p_j(s)$ for $j≠r$. On a hit, do nothing.
On a miss, leave $j≠r$ empty with probability
$(p_j(t)-p_j(s))/p_r(s)$. When the denominator is zero the miss has
probability zero and an arbitrary legal move can be specified there.
The increases sum to the mass at $r$. This realizes the next distribution
for each fixed request sequence. Expected cost for this step is

$$
A(s,r)=\sum_{j≠r}(p_j(t)-p_j(s))d_{rj}.
$$

The [Lean model](lean/Proofs/TwoServer.lean) uses integer masses with a
common denominator. A comparator can choose any new hole $j≠r$ and pays
$d_{ij}$ from its old hole $i$. The proposed certification route is to
formalize the distribution update, identify the offline cost with the
minimum over serving traces, and lift the step inequality to real weights.

## Candidate construction for positive weights

Let $V_i$ be the minimum accumulated charge to finish with hole $i$,
allowing a final move. Start with $V_i=0$ at the initial hole and that
hole's weight at the other sites. Request $r$ leaves every other entry
unchanged and sets

$$
(T_r V)_r=\min_{i≠r}(V_i+w_i).
$$

The update is monotone on admissible vectors because $V_j≤V_i+w_i$
for every pair. Normalize by subtracting the smallest entry. Write
$t=T_r s-m_r(s)\mathbf{1}$, with $m_r(s)=\min_i(T_r s)_i$.
Integer weights give finitely many states because the normalized entries
are nonnegative integers bounded by the largest weight.

Solve for a function $H$ on these states and a scalar $λ$ (the speed),
fixing one value of $H$ to zero. The proposed probabilities are

$$
\sum_r \frac{m_r(s)+H(t_r)-H(s)}{w_r}=λ,\qquad
p_r(s)=\frac{m_r(s)+H(t_r)-H(s)}{λ w_r}.
$$

The equation forces unit total mass. Feasibility also needs nonnegativity,
correct initial mass and the transition inequalities above. The
[probe](code/probe.py) checks these separately. For each comparator hole
$i$, define the credit

$$
C(s,i)=2(s_i-H(s))+w_i-λ\sum_k p_k(s)w_k.
$$

The tested inequality is $λ A(s,r)+C(t,j)≤d_{ij}+C(s,i)$ for every
$j≠r$. Adding over the sequence cancels intermediate credits. A bounded
credit gives competitive coefficient $1/λ$. For weights $(1,2,3)$ the
table uses $3207p$ and $4956C$, with $λ=3207/4956$.

## Why this particular system?

Take independent requests with probabilities $q_i=μ/w_i$, where
$μ=(\sum_i 1/w_i)^{-1}$. Any policy that moves only on a miss has expected
charge $μ$ per request because the current hole is independent of the next
request. The equation for $H$ predicts an average offline charge $μλ$,
up to bounded endpoint terms. Proving both statements in the full model
would give a matching lower bound for that metric. This would also explain
why the example recovers a known fraction.

## Questions at the end of the pilot

1. **Construct a feasible potential.** Try expected offline costs of a
   random future suffix. For a fixed suffix with costs $Y_i$ from each
   starting hole, put $F(V)=\min_i(V_i+Y_i)$. For $j≠r$, increasing
   $V_j$ can only increase or preserve $F(T_r V)-F(V)$, since that
   difference equals
   $\max(0,\min(\min_{i≠r}(V_i+Y_i),(T_r V)_r+Y_r)-V_r-Y_r)$
   on admissible vectors. Test whether averaging and taking a normalized
   limit preserves this property and gives the required equation for $H$.
   This would explain why mass outside the request never decreases.
2. **Control the speed.** The needed estimate is $λ≥1-1/e$. For integer
   weights try analyzing successive requests to the heaviest site. Between
   them only two coordinates evolve, and repeated requests to the same
   site do not change the work vector. Bound the loss from the heavy site's
   cost cap over a full cycle, accounting for the initial gap. A bound
   from a single chosen starting state need not hold in stationarity.
3. **Close the metric domain.** Either work directly over real weights
   or pass to a limit of policies on rational approximants. A limit needs
   a bounded additive constant and one causal policy valid on every finite
   sequence. Treat a zero weight separately if the inverse-weight argument
   degenerates. A family of approximate guarantees with unbounded credits
   would be insufficient.
