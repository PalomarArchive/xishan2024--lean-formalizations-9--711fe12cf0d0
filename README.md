# Exact Preparation, Clock and Work Costs

Lean formalizations of selected results in Vienna Open Quantum Problems 16 and 46.

To prepare n copies of ψ, a finite circuit of Pauli rotations exp(iθP) acts only on the output register and prepares ψ⊗ⁿ from the all-zero state up to global phase. The cost Cₙ(ψ) is the infimum, over all such circuits, of the sum of the absolute rotation angles |θ|.

- **16:** At each positive one-copy preparation cost, the achievable asymptotic tensor-power rates contain a nonempty open interval. At cost π/2, every rate in [0, π/2) is achievable and the closure of the achievable rates is [0, π/2]. For sufficiently large one-copy preparation cost c, normalized states on ⌈c²⌉ qubits with that same cost can have distinct asymptotic preparation rates, as shown by explicit bounds using an AKS sorting network. There are universal constants A, B > 0 such that, for every sufficiently large c, every rate in (A(log c)², c − B) is realized on ⌈c²⌉ qubits by a state with one-copy cost c.

The all-zero computational-basis ray has zero preparation cost. Every other computational-basis ray has cost π/2 for any positive copy count, while every fixed normalized nonbasis state has linear cost growth. The register size and one-copy cost do not determine the asymptotic growth order.

For a normalized state with one-copy cost c and any n ≥ 1, the n-copy cost lies between n arsinh(min{c, |c − π/2|}/(√2 π)) and nc. At fixed c ≥ 0, the supremum over states on arbitrary finite registers is nc.

- **46:** Fixed-gap plus-clock feasibility has a finite coefficient characterization. For a fixed positive gap, we determine the least feasible number of equal-superposition qubit clock copies, or determine that no finite number suffices. The procedure takes exact encodings of the relevant energy congruences and integer quotients, and isolating encodings of the algebraic Choi entries. Arbitrary positive-gap feasibility is governed by the required gap group and, for a nonzero cyclic group, by its generator test. For extreme channels admitting a single-level Gram certificate under the stated thermal-model hypotheses, optimal work is attained if and only if the signed energy table satisfies a finite Newton-face positivity criterion.

For β > 0, finite work is feasible exactly when a thermal-weight Gram certificate exists. When feasible, the infimal budget factor is max{1, inf Hβ/(RβBβ)}, where H, R and B are the output rank, clock-level and occupied auxiliary-level tables. Budget factor 1 is feasible exactly when a thermal-weight certificate satisfies H ≤ RB. An infimal budget factor greater than 1 is attained exactly when a saturated certificate exists. Every budget factor strictly above a finite infimum is feasible.

The Lean declaration states the fixed-clock budget formula at the level of Gram certificates. In the physical model of the manuscript, the clock has a positive semidefinite, trace-one state, and the target Choi matrix is positive semidefinite with output partial trace equal to the input identity.

For an extreme channel at β > 0 with positive clock weights, finite work is feasible exactly when a single-occupied-level Gram certificate exists. When feasible, the Gram family is unique and the infimal budget factor is max{1, H₀,β/Rβ}, where H₀ is the rank table of that family. The separate Newton-face test assumes β ≠ 0 and an existing single-level certificate and characterizes attainment of the infimum.

With no clock, zero system Hamiltonian, and inverse temperature β = 1, there is no uniform algorithm over variable-dimensional positive-definite rational Schur channels to:

1. Approximate the work infimum to arbitrary prescribed accuracy.
2. Decide whether zero work is attainable.
3. Decide whether the work infimum is zero.

The vendored AKS sources retain their Apache-2.0 license; see `AKS/LICENSE`. The vendored Foundation, MIPRE, MIPStarRE, POLY, and TauCeti sources retain their respective Apache-2.0 licenses.
