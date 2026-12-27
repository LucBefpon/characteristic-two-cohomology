import CharTwo.HighestTransverse
import CharTwo.HighestBorel
import CharTwo.HighestStabilizers
import CharTwo.HighestCoefficients
import CharTwo.HighestMonoid
import CharTwo.HighestCycles
import CharTwo.HighestTangentCone
import CharTwo.HighestSL2Derivations

/-!
# Umbrella theorem for Lemma 2.2, Proposition 10.7, Section 9 reduced tangent cone, and Example 10.3

Bundles all four formalized additions from the frozen 48-page reference manuscript into a
single theorem `CharTwo.highestTheorem`:

1. **Part 1 — Lemma 2.2 (`lem:borel`, `eq:transverse`, `SL₂` remark)** (`cascade.tex` L107–184):
   - Direct sum decomposition `IsCompl (adImage F d E) (L_K F E)` in `V_- = g / Lie B`.
   - Zariski density of the Borel orbit `B · X̄` in `V_-`.
   - Stabilizer equalities `(B ∩ C_G(n))_red = T₀ = (B ∩ C_G(X))_red` (both on `K`-points and
     scheme-theoretically as radical ideals in `A`), with `T₀ = Ann_T Γ` a subtorus of rank `r(T) - r`.
   - The `SL₂` remark distinguishing `T₀ = 1` from `T^{w₀} ≃ μ₂`.

2. **Part 2 — Proposition 10.7 (`prop:highest`, `eq:highest`, rank-1 remark)** (`degrees.tex` L289–376):
   - Extremal matrix coefficients `a_λ` (`λ` dominant): `a_λ(n) = 1`, `a_λ * a_μ = a_{λ+μ}`,
     `G.σ a_λ = a_{λ^*}`, exact ordinary order `a_λ ∈ G.m^{d(λ)} \ G.m^{d(λ)+1}`, and initial form
     `p_λ ∈ Q_B^U` with `p_λ(X) = 1`.
   - Monoid algebra isomorphism `Q_B^U ≃ₐ[K] AddMonoidAlgebra K (Λ_K d)` via evaluation at `X`
     in each weight, with every weight line `(Q_B^U)_χ` (`χ ∈ Λ_K d`) 1-dimensional of homogeneous
     degree `(d.degree χ / 2).toNat` (`Even (d.degree χ)`).
   - Cycle criterion `(Q_B^U)_χ ⊆ ker d_Q ↔ χ ∈ 2P ↔ χ ∈ 2Λ`, equality
     `Q_B^U ⊓ ker d_Q = ⨆_{χ ∈ 2P} (Q_B^U)_χ`, and `K`-algebra isomorphisms
     `(Q_B^U ⊓ ker d_Q) ≃ₐ[K] H_G^U` and `≃ₐ[K] (G.FirstExt)^U` sending `p_λ ↦ [p_λ]` for `λ ∈ Λ`.
   - Rank-one illustration: `Q_B^U ≃ₐ[K] K[X]` on weight `α`; for `SL₂` the generator is a cycle
     (`QBUCycles = QBU`), while for `PGL₂` only its even powers are cycles.

3. **Part 3 — Section 9 reduced tangent cone of `I` at `1`** (`orbits.tex` L76–83):
   - `(involutionInitialIdeal G red.smooth).radical = G.polyD.equations.radical`, yielding a
     canonical graded `K`-algebra isomorphism `ReducedTangentCone G red.smooth ≃ₐ[K] G.Cone`.

4. **Part 4 — Example 10.3 (`ex:sl2`) derivations & Tate pullbacks** (`degrees.tex` L200–216):
   - Explicit Lie derivations and infinitesimal invariants on `k[N]` for `SL₂`, `GL₂`, and `PGL₂`.
   - Exact `μ₂`-character of `b, c` and Tate pullbacks `T_{GL₂}, T_{PGL₂} → T_{SL₂} = K[b, c]`
     with exact image `K[b², bc, c²]` and symbols `u², uv, v²`.
-/
namespace CharTwo
open AffineGroup AffineGroup.Flag AffineGroup.Flag.Data CharTwo.Lattice CharTwo.Highest
noncomputable section
set_option autoImplicit false

/-- Part 1 (Lemma 2.2): `eq:transverse`, Borel density in `V_-`, stabilizers `T₀`, and `SL₂` remark. -/
def LemmaBorelStatement : Prop :=
  (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
      {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data)
      (r : d.CascadeParameters) (E : ↥d.cascade → G.lie) (_hE : d.NegativeVectors E),
    IsCompl (adImage F d E) (L_K F E) ∧
    (∀ (f : G.Q) (hf : f ∈ Q_B F),
      (∀ (b : G.Point K) (hb : b ∈ F.plus), evalVminus F (barAd F b hb (X_bar F E)) ⟨f, hf⟩ = 0) →
      f = 0) ∧
    (∃ T : G.Torus (F.rank - d.r), T.τ.range = T₀ d) ∧
    (∀ hn : r.n ^ 2 = 1,
      F.plus ⊓ (G.involutionAction red.smooth).stabilizer (involutionEval r.n hn) = T₀ d ∧
      (Hull.ideal F.plus ⊔
        ((G.involutionAction red.smooth).schemeStabilizer (involutionEval r.n hn)).ideal).radical =
        Hull.ideal (T₀ d)) ∧
    F.plus ⊓ G.adjoint.stabilizer (G.model.atVector (∑ i, E i)) = T₀ d ∧
    (Hull.ideal F.plus ⊔
      (G.adjoint.schemeStabilizer (G.model.atVector (∑ i, E i))).ideal).radical =
      Hull.ideal (T₀ d)) ∧
  (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
      (F : (SL2.group K).Flag) (d : F.Data),
    T₀ d = ⊥ ∧
    (∀ (R : Type) [CommRing R] [Algebra K R], Nonempty (T_w0_fixed F d R ≃* mu2 R)) ∧
    (∀ t : TorusPoints K F.rank, F.T.τ t ∈ T₀ d → character (SL2.ω d) t = 1) ∧
    (∃ t : T_w0_fixed F d (Symbol.Jets.Trunc K 2),
      let val : (Symbol.Jets.Trunc K 2)ˣ :=
        ∏ i : Fin F.rank, (F.T.chartEquiv (Symbol.Jets.Trunc K 2) t.val i) ^ (SL2.ω d i)
      val ≠ 1 ∧ val ^ 2 = 1))

/-- Part 2 (Proposition 10.7): extremal matrix coefficients, `Q_B^U ≃ K[Λ_K]`, cycle criterion,
`eq:highest` for `H_G^U` and `(FirstExt)^U`, and the rank-one `SL₂` vs `PGL₂` illustration. -/
def PropHighestStatement : Prop :=
  (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
      {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (red : G.Reductive) (F : G.Flag) (d : F.Data)
      (r : d.CascadeParameters),
    (∀ (lam : F.P) (hlam : d.Dominant lam),
      extremalCoeff red F d r lam hlam ∈ G.m ^ (d.degree lam).toNat ∧
      extremalCoeff red F d r lam hlam ∉ G.m ^ ((d.degree lam).toNat + 1) ∧
      initialForm red F d r hlam ∈ QBU F ∧
      G.model.atVector r.X (initialForm red F d r hlam) = 1) ∧
    (Nonempty (QBU F ≃ₐ[K] AddMonoidAlgebra K (Λ_K d)) ∧
      (∀ χ : Λ_K d,
        Even (d.degree χ.val) ∧
        Module.finrank K (QBUWeight F d χ.val) = 1 ∧
        (qbuGenerator red F d r χ).val.IsHomogeneous (d.degree χ.val / 2).toNat ∧
        (QBUWeight F d χ.val ≤ LinearMap.ker G.polyD.d.toLinearMap ↔
          ∃ μ : F.P, χ.val = μ + μ)) ∧
      (∀ χ : F.P, χ ∉ Λ_K d → QBUWeight F d χ = ⊥)) ∧
    ((QBUCycles F).toSubmodule =
        ⨆ (χ : Λ_K d) (_ : ∃ μ : F.P, χ.val = μ + μ), QBUWeight F d χ.val) ∧
    (Function.Bijective (qbuCyclesToH F) ∧
      Nonempty (QBUCycles F ≃ₐ[K] G.cupAction.upperFixed F) ∧
      Nonempty (QBUCycles F ≃ₐ[K] G.extAction.upperFixed F))) ∧
  (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
      (F : (SL2.group K).Flag) (d : F.Data) (r : d.CascadeParameters),
    let α : F.P := SL2.ω d + SL2.ω d
    ∃ (hα : α ∈ Λ_K d),
      let q_α := qbuGenerator (SL2.reductive K) F d r ⟨α, hα⟩
      (∃ e : QBU F ≃ₐ[K] Polynomial K, e q_α = Polynomial.X) ∧
        (SL2.group K).polyD.d q_α.val = 0 ∧
        QBUCycles F = QBU F) ∧
  (∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
      (F : (PGL2.group K).Flag) (d : F.Data) (r : d.CascadeParameters),
    let := PGL2.finite_type K
    let α : F.P := PGL2.α d
    ∃ (hα : α ∈ Λ_K d),
      let q_α := qbuGenerator (PGL2.reductive K) F d r ⟨α, hα⟩
      (∃ e : QBU F ≃ₐ[K] Polynomial K, e q_α = Polynomial.X) ∧
        (PGL2.group K).polyD.d q_α.val ≠ 0 ∧
        ∀ n : ℕ, (PGL2.group K).polyD.d (q_α ^ n).val = 0 ↔ Even n)

/-- Part 3 (Section 9, `orbits.tex` L76–83): reduced tangent cone of `I` at `1` equals `N`. -/
def ReducedTangentConeStatement : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]
      {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
      (G : AffineGroup K A) (red : G.Reductive),
    (involutionInitialIdeal G red.smooth).radical = G.polyD.equations.radical ∧
    Nonempty (ReducedTangentCone G red.smooth ≃ₐ[K] G.Cone)

attribute [local instance] GL2.finite_type PGL2.finite_type

/-- Part 4 (Example 10.3, `degrees.tex` L200–216): explicit Lie derivations on `k[N]` and
Tate pullbacks for `SL₂`, `GL₂`, and `PGL₂`. -/
def ExampleSL2Statement : Prop :=
  ∀ (K : Type) [Field K] [CharP K 2],
    (∀ P Q : SL2.P K,
      (sl2ConeForm K P Q ∈
          ((SL2.group K).coneAction (SL2.reductive K).smooth).lieInvariants ↔ Q = 0) ∧
      (gl2ConeForm K P Q ∈
          ((GL2.group K).coneAction (GL2.reductive K).smooth).lieInvariants ↔
        Q = 0 ∧ P ∈ PGL2.E K)) ∧
    (∀ z : (PGL2.group K).Cone,
      z ∈ ((PGL2.group K).coneAction (PGL2.reductive K).smooth).lieInvariants ↔
        PGL2.plane K z ∈ PGL2.E K) ∧
    (PGL2.odd K (SL2.b K) = SL2.b K ∧ PGL2.odd K (SL2.c K) = SL2.c K ∧
      SL2.b K ∉ PGL2.even K ∧ SL2.c K ∉ PGL2.even K) ∧
    ((GL2.toSL K).pullT.range =
        Algebra.adjoin K {SL2.tate K (MvPolynomial.X 0 ^ 2),
          SL2.tate K (MvPolynomial.X 0 * MvPolynomial.X 1),
          SL2.tate K (MvPolynomial.X 1 ^ 2)} ∧
      (PGL2.projection K).pullT.range =
        Algebra.adjoin K {SL2.tate K (MvPolynomial.X 0 ^ 2),
          SL2.tate K (MvPolynomial.X 0 * MvPolynomial.X 1),
          SL2.tate K (MvPolynomial.X 1 ^ 2)})

/-- Complete combined theorem bundling all four manuscript additions. -/
def HighestTheorem : Prop :=
  LemmaBorelStatement ∧ PropHighestStatement ∧
  ReducedTangentConeStatement ∧ ExampleSL2Statement

theorem highestTheorem : HighestTheorem := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro K _ _ _ A _ _ _ G red F d r E hE
    refine ⟨transverse red F d hE,
      fun f hf hvan => congrArg Subtype.val (borel_orbit_dense_Vminus' red F d hE ⟨f, hf⟩ hvan),
      T₀_torus d,
      fun hn => ⟨borel_inter_stabilizer_n red F d r hn,
        borel_inter_stabilizer_n_radical red F d r hn⟩,
      borel_inter_stabilizer_X red F d hE,
      borel_inter_stabilizer_X_radical red F d hE⟩
  · intro K _ _ _ F d
    exact sl2_T0_vs_Tw0 F d
  · intro K _ _ _ A _ _ _ G red F d r
    refine ⟨fun lam hlam =>
      ⟨(extremalCoeff_order red F d r hlam).1,
       (extremalCoeff_order red F d r hlam).2,
       ⟨initialForm_mem_Q_B red F d r hlam, initialForm_upperFixed red F d r hlam⟩,
       initialForm_at_X red F d r hlam⟩,
      ⟨⟨qbuEquiv red F d r⟩,
       fun χ => ⟨qbuGenerator_even_degree red F d r χ,
         qbu_weight_finrank red F d r χ,
         qbuGenerator_homogeneous red F d r χ,
         qbu_cycle_iff red F d r χ⟩,
       fun χ hχ => qbu_weight_eq_bot_of_not_mem red F d r hχ⟩,
      QBUCycles_eq_iSup_even red F d r,
      ⟨⟨qbuCyclesToH_injective red F d r, qbuCyclesToH_surjective red F d r⟩,
       ⟨highestCyclesEquivH red F d r⟩,
       ⟨highestCyclesEquivExt red F d r⟩⟩⟩
  · intro K _ _ _ F d r
    exact sl2_qbu_rank_one F d r
  · intro K _ _ _ F d r
    exact pgl2_qbu_rank_one F d r
  · intro K _ _ _ A _ _ _ G red
    exact ⟨involutionInitialIdeal_radical_eq G red, ⟨reducedTangentConeEquiv G red⟩⟩
  · intro K _ _
    have hmu := sl2_generators_mu2_character K
    have htp := tate_pullbacks_and_symbols K
    exact ⟨fun P Q => ⟨sl2_cone_lieInvariants_iff K P Q, gl2_cone_lieInvariants_iff K P Q⟩,
      fun z => pgl2_cone_lieInvariants_iff K z,
      ⟨hmu.1, hmu.2.1, hmu.2.2.1, hmu.2.2.2.1⟩,
      ⟨htp.1, htp.2.1⟩⟩

end
end CharTwo
