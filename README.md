# Universal Barba–Ehlich–Wojtas Orthogonal $\ell^1$ Ceilings, Pinching–Hermite Nuclear Duality, Hadamard-Core Polar Laws, and the $N = 6$ $\ell^1$-vs.-$\ell^4$ Bifurcation on $\mathrm{O}(N)$

Standalone five-layer verified mathematics & quantum-geometry research package (Eriksson Lab, 2026).

## Main Results
1. **Universal Odd-$N$ Barba–Hermite Orthogonal $\ell^1$ Ceiling:** For every odd $N \ge 3$, $\max_{O \in \mathrm{O}(N)} \|O\|_1 \le \max_{S \in \{\pm 1\}^{N \times N}} \|S\|_* \le \sqrt{2N-1} + (N-1)\sqrt{N-1} < N^{3/2}$ (squared gap $N^2$), saturated iff $S$ is a Barba matrix ($2N-1 = k^2$, forcing $N \equiv 1 \pmod 4$: realized with strict sign preservation at $N=5$ by Grover $G_5$ with $11$ and at $N=13$ by $\mathrm{PG}(2,3)$ with $5 + 24\sqrt{3}$), while ruling out saturation for all $N \equiv 3 \pmod 4$.
2. **Universal $N \equiv 2 \pmod 4$ Ehlich–Wojtas Pinching–Hermite Ceiling & Belevitch Obstruction:** Via $\mathbb{F}_2$-parity bipartition, Bhatia pinching $\operatorname{Tr}(G^{1/2}) \le \operatorname{Tr}(G_{AA}^{1/2}) + \operatorname{Tr}(G_{BB}^{1/2})$, block Hermite certification, and equal-split concavity, $\max_{O \in \mathrm{O}(N)} \|O\|_1 \le \max_{S \in \{\pm 1\}^{N\times N}} \|S\|_* \le (N-2)\sqrt{N-2} + 2\sqrt{2N-2} < N^{3/2}$ for all $N \equiv 2 \pmod 4$. Saturated with exact sign preservation at $N = 6$ ($8+2\sqrt{10}$), $N = 10$ ($22\sqrt{2}$), and $N = 14$ ($24\sqrt{3}+2\sqrt{26}$), while Belevitch's sum-of-two-squares criterion strictly obstructs saturation at $N = 22$ ($2N-2 = 42 \neq x^2 + y^2$).
3. **Universal $N = 4s - 1$ Hadamard-Core Polar Law & Hermite–Zauner Correspondence:** For every Hadamard core $K_{4s-1}$, its polar factor $O_N^\star = \frac{1}{2\sqrt{s}}K_N + \frac{1-2\sqrt{s}}{2\sqrt{s}N}J_N \in \mathrm{O}(N)$ preserves all signs for all $s \ge 1$, saturates $\frac{1}{N}\|O_N^\star\|_1 = \frac{1+(N-1)\sqrt{N+1}}{N}$ (identical to the odd-$d$ Hermite–Zauner Wigner Mana constant!), and achieves closed-form $\|O_{4s-1}^\star\|_4^4$ ($\frac{11}{9}$ at $N=3$, $\frac{76-12\sqrt{2}}{49}$ at $N=7$, $\frac{493-40\sqrt{3}}{363}$ at $N=11$, $\frac{57}{50}$ at $N=15$).
4. **The $N = 6$ $\ell^1$-vs.-$\ell^4$ Bifurcation & Exact Riemannian Hessian Rigidity:** Exact coincidence of $\ell^1$ and $\ell^4$ extremizers on $N \in \{2,3,4,5\}$ bifurcates strictly at $N = 6$ (and $N = 10, 14$) between Ehlich–Wojtas polar maximizers $Q_N$ and conference minimizers $C_N/\sqrt{N-1}$, backed by exact positive-definite Riemannian Hessian spectra on $\mathfrak{so}(N)$: $G_5 \to \{\frac{4}{5}^{[6]}, \frac{56}{25}^{[4]}\}$, $C_6/\sqrt{5} \to \{\frac{4}{25}^{[5]}, \frac{8}{5}^{[10]}\}$, and $O_7^\star$ ($21/21$ positive $\mathrm{LDL}^T$ pivots in $\mathbb{Q}(\sqrt{2})$).

## Reproduction (5 Layers)
```bash
python3 verify_orthogonal_l1_l4_duality.py
lean -j 2 -DwarningAsError=true lean/BarbaEhlichWojtasOrthogonal.lean
pytest -q tests/test_adversarial.py
python3 scripts/generate_figures.py
cd paper && pdflatex main.tex && bibtex main && pdflatex main.tex && pdflatex main.tex
```

## License
MIT (code & Lean proofs), CC-BY-4.0 (manuscript).
