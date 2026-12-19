import CharTwo.ExampleG2SL4Cohomology
import CharTwo.DegreeTheorem
import CharTwo.DerivedEvaluation

/-!
# Group-level comparison of type `G₂` and `SL₄` (Example 10.6, Part 3a)

1. For any connected reductive group `G` over a char-2 field `K`:
   - `evalH_injective_of_reductive`: `G.evalH` is injective (via `theoremAFields`).
   - `sqMapH` and `sqMapExt`: canonical injective ring homomorphisms `G.Cone →+* G.H` and
     `G.Cone →+* G.FirstExt` characterized by `G.evalH (sqMapH b) = b ^ 2`.
   - Over algebraically closed `K`, `Degree.degree (sqMapH G red) _ = 2 ^ d.f` via
     `propositionDegrees` / `DegreeTheorem`:
     * For concrete `SL₄`: `r = 2`, `t₀ = 1`, `f = 1`, hence **`[Frac H_{SL₄} : k(N_{SL₄})²] = 2`**.
     * For ANY reductive `G` of type `G₂` (`SimplyConnected` or equivalently `IsAdjoint`):
       `r = 2`, `t₀ = 0`, `f = 2`, hence **`[Frac H_G : k(N_G)²] = 4`**.
2. For ANY connected reductive `G` equipped with ANY Lie algebra isomorphism
   `φ : G.lie ≃ₗ[K] psl₄(K)` (bracket-preserving only):
   - Automatic restrictedness (`L.restrictedEquiv`, `L.map_rsq`), since `psl₄` has zero center.
   - Canonical surjective restricted Lie quotient `L.sl4ToG : (SL4.group K).lie → G.lie` with
     kernel `K · I_lie` and unique square-zero lifts on geometric points (`IsAlgClosed K`).
   - Graded `K`-algebra isomorphisms `L.cohomH : G.H ≃ₐ[K] (SL4.group K).H` and
     `L.cohomExt : G.FirstExt ≃ₐ[K] (SL4.group K).FirstExt` compatible with evaluation and
     pullback of reduced nullcones `L.pullCone : G.Cone →ₐ[K] (SL4.group K).Cone`.
   - Commutative square `sqMapH_SL4 ∘ L.pullCone = L.cohomH ∘ sqMapH_G`, yielding injectivity of
     `L.pullCone` over ANY char-2 field `K`, and for `G` of type `G₂` over algebraically closed `K`:
     **`[Frac k[N_{SL₄}] : Frac k[N_G]] = 2`** (`Degree.degree L.pullCone = 2`).
-/
namespace CharTwo.G2SL4
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.AlgebraAction AffineGroup.Flag.Data MvPolynomial
open CharTwo.DegreeTable

attribute [local instance] SL4.finite_type

private theorem algEquiv_toRingHom_injective {K R S : Type} [CommSemiring K]
    [Semiring R] [Semiring S] [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    Function.Injective e.toRingHom :=
  e.injective

private theorem algEquiv_toRingHom_surjective {K R S : Type} [CommSemiring K]
    [Semiring R] [Semiring S] [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) :
    Function.Surjective e.toRingHom :=
  e.surjective

private theorem algEquiv_toRingHom_apply {K R S : Type} [CommSemiring K]
    [Semiring R] [Semiring S] [Algebra K R] [Algebra K S] (e : R ≃ₐ[K] S) (x : R) :
    e.toRingHom x = e x := rfl

private theorem algHom_toRingHom_apply {K R S : Type} [CommSemiring K]
    [Semiring R] [Semiring S] [Algebra K R] [Algebra K S] (f : R →ₐ[K] S) (x : R) :
    f.toRingHom x = f x := rfl

private theorem mem_iff_of_conj_equiv {K H₁ H₂ E₁ E₂ : Type} [CommSemiring K]
    [Semiring H₁] [Semiring H₂] [Semiring E₁] [Semiring E₂]
    [Algebra K H₁] [Algebra K H₂] [Algebra K E₁] [Algebra K E₂]
    (b₁ : H₁ ≃ₐ[K] E₁) (b₂ : H₂ ≃ₐ[K] E₂) (f : H₁ ≃ₐ[K] H₂)
    (PH₁ : Submodule K H₁) (PH₂ : Submodule K H₂)
    (PE₁ : Submodule K E₁) (PE₂ : Submodule K E₂)
    (hb₁ : ∀ y, b₁ y ∈ PE₁ ↔ y ∈ PH₁)
    (hb₂ : ∀ y, b₂ y ∈ PE₂ ↔ y ∈ PH₂)
    (hf : ∀ y, f y ∈ PH₂ ↔ y ∈ PH₁)
    (x : E₁) :
    (b₁.symm.trans (f.trans b₂)) x ∈ PE₂ ↔ x ∈ PE₁ := by
  obtain ⟨y, rfl⟩ := b₁.surjective x
  change b₂ (f (b₁.symm (b₁ y))) ∈ PE₂ ↔ b₁ y ∈ PE₁
  rw [b₁.symm_apply_apply, hb₂, hb₁]
  exact hf y

private theorem degree_left_of_comm_square
    {B₁ B₂ H₁ H₂ : Type} [CommRing B₁] [CommRing B₂] [CommRing H₁] [CommRing H₂]
    [IsDomain B₁] [IsDomain B₂] [IsDomain H₁] [IsDomain H₂]
    (p : B₁ →+* B₂) (hp : Function.Injective p)
    (s₁ : B₁ →+* H₁) (hs₁ : Function.Injective s₁)
    (s₂ : B₂ →+* H₂) (hs₂ : Function.Injective s₂)
    (e : H₁ →+* H₂) (he_inj : Function.Injective e) (he_surj : Function.Surjective e)
    (hcomm : ∀ b, s₂ (p b) = e (s₁ b))
    (hd₁ : Degree.degree s₁ hs₁ = 4) (hd₂ : Degree.degree s₂ hs₂ = 2) :
    Degree.degree p hp = 2 := by
  have h1 := Degree.degree_comp p hp s₂ hs₂
  have h2 := Degree.degree_comp s₁ hs₁ e he_inj
  have hcong :
      Degree.degree (s₂.comp p) (hs₂.comp hp) =
      Degree.degree (e.comp s₁) (he_inj.comp hs₁) :=
    Degree.degree_congr _ _ _ hcomm
  have hbij : Degree.degree e he_inj = 1 :=
    Degree.degree_bijective e he_inj he_surj
  rw [hd₂] at h1
  rw [hd₁, hbij, mul_one] at h2
  have hmul : Degree.degree p hp * 2 = 4 := h1.trans (hcong.trans h2.symm)
  omega

/-! ### Canonical squaring maps `k[N] → H` and field degrees via `propositionDegrees` -/

section CanonicalSquareMap
variable {K : Type} [Field K] [CharP K 2]

/-- Over any char-2 field `K`, for any differential algebra with injective evaluation map, there is
a unique ring homomorphism `sqMapDiff : D.Cone →+* D.H` satisfying `D.eval (sqMapDiff b) = b ^ 2`. -/
def sqMapDiff {Q : Type} [CommRing Q] [Algebra K Q] (D : Differential K Q)
    (heval : Function.Injective D.eval) : D.Cone →+* D.H where
  toFun b := Classical.choose (D.square_in_range b)
  map_one' := heval <| by
    rw [Classical.choose_spec (D.square_in_range 1), one_pow, map_one]
  map_mul' a b := heval <| by
    rw [Classical.choose_spec (D.square_in_range (a * b)), map_mul,
      Classical.choose_spec (D.square_in_range a),
      Classical.choose_spec (D.square_in_range b), mul_pow]
  map_zero' := heval <| by
    rw [Classical.choose_spec (D.square_in_range 0), zero_pow (by decide : 2 ≠ 0), map_zero]
  map_add' a b := heval <| by
    rw [Classical.choose_spec (D.square_in_range (a + b)), map_add,
      Classical.choose_spec (D.square_in_range a),
      Classical.choose_spec (D.square_in_range b), pow_two (a + b), add_mul, mul_add, mul_add,
      mul_comm b a, add_assoc, ← add_assoc (a * b), CharTwo.twice K (a * b), zero_add,
      pow_two, pow_two]

theorem eval_sqMapDiff {Q : Type} [CommRing Q] [Algebra K Q] (D : Differential K Q)
    (heval : Function.Injective D.eval) (b : D.Cone) :
    D.eval (sqMapDiff D heval b) = b ^ 2 :=
  Classical.choose_spec (D.square_in_range b)

theorem sqMapDiff_injective {Q : Type} [CommRing Q] [Algebra K Q] (D : Differential K Q)
    (heval : Function.Injective D.eval) : Function.Injective (sqMapDiff D heval) := by
  intro a b hab
  have hsq : a ^ 2 = b ^ 2 := by
    rw [← eval_sqMapDiff D heval a, ← eval_sqMapDiff D heval b, hab]
  have hneg : -b = b := neg_eq_of_add_eq_zero_right (CharTwo.twice K b)
  have hsub : (a - b) ^ 2 = 0 := by
    rw [sub_eq_add_neg, hneg, pow_two, add_mul, mul_add, mul_add, mul_comm b a,
      add_assoc, ← add_assoc (a * b), CharTwo.twice K (a * b), zero_add, ← pow_two, ← pow_two,
      hsq, CharTwo.twice K]
  let := D.cone_reduced
  exact sub_eq_zero.mp (IsReduced.eq_zero (a - b) ⟨2, hsub⟩)

variable {A : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]

/-- For any reductive group over any char-2 field `K`, `G.evalH` is injective (via `theoremAFields`). -/
theorem evalH_injective_of_reductive (G : AffineGroup K A) (red : G.Reductive) :
    Function.Injective G.evalH := by
  have hinj := ((theoremAFields K).at_group G red).cohomology.bijective.1
  intro x y hxy
  exact hinj (Subtype.ext hxy)

theorem evalPoly_injective_of_reductive (G : AffineGroup K A) (red : G.Reductive) :
    Function.Injective G.polyD.eval := by
  intro x y hxy
  obtain ⟨a, rfl⟩ := G.comparison.surjective x
  obtain ⟨b, rfl⟩ := G.comparison.surjective y
  have h1 : G.evalH a = G.evalH b := by
    rw [G.evalH_compare, G.evalH_compare, hxy]
  exact congrArg G.comparison (evalH_injective_of_reductive G red h1)

/-- Canonical ring homomorphism `k[N_G] →+* H_G` sending `b` to the unique class with `evalH x = b²`. -/
def sqMapH (G : AffineGroup K A) (red : G.Reductive) : G.Cone →+* G.H :=
  G.comparison.symm.toRingHom.comp (sqMapDiff G.polyD (evalPoly_injective_of_reductive G red))

theorem evalH_sqMapH (G : AffineGroup K A) (red : G.Reductive) (b : G.Cone) :
    G.evalH (sqMapH G red b) = b ^ 2 := by
  rw [G.evalH_compare]
  change G.polyD.eval (G.comparison (G.comparison.symm
    (sqMapDiff G.polyD (evalPoly_injective_of_reductive G red) b))) = b ^ 2
  rw [G.comparison.apply_symm_apply]
  exact eval_sqMapDiff G.polyD (evalPoly_injective_of_reductive G red) b

theorem sqMapH_injective (G : AffineGroup K A) (red : G.Reductive) :
    Function.Injective (sqMapH G red) :=
  (algEquiv_toRingHom_injective G.comparison.symm).comp
    (sqMapDiff_injective G.polyD (evalPoly_injective_of_reductive G red))

/-- Canonical ring homomorphism `k[N_G] →+* FirstExt_G` corresponding to `k(N_G)² ↪ Frac FirstExt_G`. -/
def sqMapExt (G : AffineGroup K A) (red : G.Reductive) : G.Cone →+* G.FirstExt :=
  G.barExt.toRingHom.comp (sqMapH G red)

theorem extEvaluation_sqMapExt (G : AffineGroup K A) (red : G.Reductive) (b : G.Cone) :
    (red.extEvaluation (sqMapExt G red b)).val = b ^ 2 := by
  change (red.extEvaluation (G.barExt (sqMapH G red b))).val = b ^ 2
  rw [red.extEvaluation_bar]
  exact evalH_sqMapH G red b

theorem sqMapExt_injective (G : AffineGroup K A) (red : G.Reductive) :
    Function.Injective (sqMapExt G red) :=
  (algEquiv_toRingHom_injective G.barExt).comp (sqMapH_injective G red)

section AlgClosedDegrees
variable [IsAlgClosed K]

private theorem reductive_orbit_conclusions (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data) :
    ∃ (n : G.Point K) (hn : n ^ 2 = 1) (x : G.lie) (hx : G.rsq x = 0)
      (o : d.OrbitOnExt red n hn x hx), o.lie.Conclusions red d.f := by
  have hdeg := propositionDegrees.degrees.degrees K G red F d
  obtain ⟨r⟩ := hdeg.existence
  obtain ⟨hn, hx, o, _, _, hlie⟩ := hdeg.both r (r.negative red)
  exact ⟨r.n, hn, ∑ i, r.E i, hx, o, hlie⟩

theorem reductive_cone_isDomain (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data) : IsDomain G.Cone := by
  obtain ⟨_, _, _, _, o, _⟩ := reductive_orbit_conclusions G red F d
  exact o.lie.domain

theorem reductive_firstExt_isDomain (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data) : IsDomain G.FirstExt := by
  let := red.domain
  obtain ⟨_, _, _, _, o, _⟩ := reductive_orbit_conclusions G red F d
  exact o.lie.bounds.domain

theorem reductive_H_isDomain (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data) : IsDomain G.H := by
  let := reductive_firstExt_isDomain G red F d
  exact Function.Injective.isDomain G.barExt.toRingHom (algEquiv_toRingHom_injective G.barExt)

/-- For any connected reductive group `G` with flag `F` and root datum `d` over algebraically
closed char-2 `K`, `[Frac FirstExt_G : k(N_G)²] = 2 ^ d.f`. -/
theorem sqMapExt_field_degree (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data) :
    letI : IsDomain G.Cone := reductive_cone_isDomain G red F d
    letI : IsDomain G.FirstExt := reductive_firstExt_isDomain G red F d
    Degree.degree (sqMapExt G red) (sqMapExt_injective G red) = 2 ^ d.f := by
  let := red.domain
  obtain ⟨_, _, _, _, o, hlie⟩ := reductive_orbit_conclusions G red F d
  let := o.lie.domain
  let := o.lie.bounds.domain
  have hfields := hlie.degree.fields
  have heq : ∀ b : G.Cone, sqMapExt G red b = o.lie.lower red.smooth b := by
    intro b
    apply o.lie.middle_injective
    have hm1 : OrbitRow.middle red.extEvaluation.toAlgHom (sqMapExt G red b) = b ^ 2 :=
      extEvaluation_sqMapExt G red b
    rw [hm1, hfields.1 b]
  rw [Degree.degree_congr (sqMapExt G red) (sqMapExt_injective G red)
    (o.lie.lower_injective red.smooth) heq]
  exact hfields.2.2.1

/-- For any connected reductive group `G` with flag `F` and root datum `d` over algebraically
closed char-2 `K`, `[Frac H_G : k(N_G)²] = 2 ^ d.f`. -/
theorem sqMapH_field_degree (G : AffineGroup K A) (red : G.Reductive)
    (F : G.Flag) (d : F.Data) :
    letI : IsDomain G.Cone := reductive_cone_isDomain G red F d
    letI : IsDomain G.H := reductive_H_isDomain G red F d
    Degree.degree (sqMapH G red) (sqMapH_injective G red) = 2 ^ d.f := by
  let := reductive_cone_isDomain G red F d
  let := reductive_firstExt_isDomain G red F d
  let := reductive_H_isDomain G red F d
  have hcomp := Degree.degree_comp (sqMapH G red) (sqMapH_injective G red)
    G.barExt.toRingHom (algEquiv_toRingHom_injective G.barExt)
  have hbij : Degree.degree G.barExt.toRingHom (algEquiv_toRingHom_injective G.barExt) = 1 :=
    Degree.degree_bijective G.barExt.toRingHom (algEquiv_toRingHom_injective G.barExt)
      (algEquiv_toRingHom_surjective G.barExt)
  rw [hbij, mul_one] at hcomp
  exact hcomp.trans (sqMapExt_field_degree G red F d)

/-- For ANY connected reductive group `G` of type `G₂` (`SimplyConnected` or `IsAdjoint`) over
algebraically closed char-2 `K`, `[Frac H_G : k(N_G)²] = 4`. -/
theorem typeG2_sqMapH_field_degree {G : AffineGroup K A} (red : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    letI : IsDomain G.Cone := reductive_cone_isDomain G red F d
    letI : IsDomain G.H := reductive_H_isDomain G red F d
    Degree.degree (sqMapH G red) (sqMapH_injective G red) = 4 := by
  let := reductive_cone_isDomain G red F d
  let := reductive_H_isDomain G red F d
  have h := sqMapH_field_degree G red F d
  have hf : d.f = 2 := (typeG2_invariants red ht sc).2.2.2.2
  rw [hf] at h
  exact h

theorem typeG2_sqMapH_field_degree_of_isAdjoint {G : AffineGroup K A} (red : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (hadj : IsAdjoint d) :
    letI : IsDomain G.Cone := reductive_cone_isDomain G red F d
    letI : IsDomain G.H := reductive_H_isDomain G red F d
    Degree.degree (sqMapH G red) (sqMapH_injective G red) = 4 := by
  obtain ⟨sc⟩ := (simplyConnected_iff_isAdjoint_G2 red ht).mpr hadj
  exact typeG2_sqMapH_field_degree red ht sc

/-- For ANY connected reductive group `G` of type `G₂`, `[Frac FirstExt_G : k(N_G)²] = 4`. -/
theorem typeG2_sqMapExt_field_degree {G : AffineGroup K A} (red : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    letI : IsDomain G.Cone := reductive_cone_isDomain G red F d
    letI : IsDomain G.FirstExt := reductive_firstExt_isDomain G red F d
    Degree.degree (sqMapExt G red) (sqMapExt_injective G red) = 4 := by
  let := reductive_cone_isDomain G red F d
  let := reductive_firstExt_isDomain G red F d
  have h := sqMapExt_field_degree G red F d
  have hf : d.f = 2 := (typeG2_invariants red ht sc).2.2.2.2
  rw [hf] at h
  exact h

end AlgClosedDegrees
end CanonicalSquareMap

/-! ### Concrete field degrees for `SL₄` (`= 2`) -/

section SL4FieldDegrees
variable (K : Type) [Field K] [CharP K 2] [IsAlgClosed K]

theorem SL4.cone_isDomain : IsDomain (SL4.group K).Cone :=
  reductive_cone_isDomain (SL4.group K) (SL4.reductive K) (SL4.stdFlag K) (SL4.stdData K)

theorem SL4.H_isDomain : IsDomain (SL4.group K).H :=
  reductive_H_isDomain (SL4.group K) (SL4.reductive K) (SL4.stdFlag K) (SL4.stdData K)

theorem SL4.firstExt_isDomain : IsDomain (SL4.group K).FirstExt :=
  reductive_firstExt_isDomain (SL4.group K) (SL4.reductive K) (SL4.stdFlag K) (SL4.stdData K)

/-- For `SL₄` over algebraically closed char-2 `K`, `[Frac H_{SL₄} : k(N_{SL₄})²] = 2`. -/
theorem SL4.sqMapH_field_degree :
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    letI : IsDomain (SL4.group K).H := SL4.H_isDomain K
    Degree.degree (sqMapH (SL4.group K) (SL4.reductive K))
      (sqMapH_injective (SL4.group K) (SL4.reductive K)) = 2 := by
  let := SL4.cone_isDomain K
  let := SL4.H_isDomain K
  have h := CharTwo.G2SL4.sqMapH_field_degree (SL4.group K) (SL4.reductive K)
    (SL4.stdFlag K) (SL4.stdData K)
  rw [SL4.stdData_f K] at h
  exact h

/-- For `SL₄` over algebraically closed char-2 `K`, `[Frac FirstExt_{SL₄} : k(N_{SL₄})²] = 2`. -/
theorem SL4.sqMapExt_field_degree :
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    letI : IsDomain (SL4.group K).FirstExt := SL4.firstExt_isDomain K
    Degree.degree (sqMapExt (SL4.group K) (SL4.reductive K))
      (sqMapExt_injective (SL4.group K) (SL4.reductive K)) = 2 := by
  let := SL4.cone_isDomain K
  let := SL4.firstExt_isDomain K
  have h := CharTwo.G2SL4.sqMapExt_field_degree (SL4.group K) (SL4.reductive K)
    (SL4.stdFlag K) (SL4.stdData K)
  rw [SL4.stdData_f K] at h
  exact h

end SL4FieldDegrees

/-! ### Central toral element `I_lie ∈ (SL4.group K).lie` -/

section SL4CentralElement
variable (K : Type) [Field K] [CharP K 2]

/-- The central toral identity matrix as a tangent vector of `SL₄`. -/
def SL4.I_lie : (SL4.group K).lie := (SL4.lieEquiv K).symm (I4 K)

theorem SL4.I_lie_central :
    ∀ x : (SL4.group K).lie, (restrictedLieOfGroup (SL4.group K)).bracket (SL4.I_lie K) x = 0 := by
  intro x
  apply (SL4.lieRestrictedEquiv K).toLinearEquiv.injective
  rw [(SL4.lieRestrictedEquiv K).map_bracket', map_zero]
  change (sl4RLie K).bracket ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (I4 K))) _ = 0
  rw [(SL4.lieEquiv K).apply_symm_apply]
  exact I4_central K _

theorem SL4.I_lie_toral :
    (SL4.group K).rsq (SL4.I_lie K) = SL4.I_lie K := by
  apply (SL4.lieRestrictedEquiv K).toLinearEquiv.injective
  have h := (SL4.lieRestrictedEquiv K).map_rsq' (SL4.I_lie K)
  change (SL4.lieRestrictedEquiv K).toLinearEquiv ((SL4.group K).rsq (SL4.I_lie K)) =
    (sl4RLie K).rsq ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm (I4 K))) at h
  rw [(SL4.lieEquiv K).apply_symm_apply, I4_toral K] at h
  refine h.trans ?_
  change I4 K = (SL4.lieEquiv K) ((SL4.lieEquiv K).symm (I4 K))
  rw [(SL4.lieEquiv K).apply_symm_apply]

theorem SL4.I_lie_ne_zero : SL4.I_lie K ≠ 0 := by
  intro h
  have h1 := congrArg (SL4.lieEquiv K) h
  rw [SL4.I_lie, (SL4.lieEquiv K).apply_symm_apply, map_zero] at h1
  exact I4_ne_zero K h1

end SL4CentralElement

/-! ### Comparison for ANY group `G` equipped with a Lie algebra isomorphism `G.lie ≃ psl₄(K)` -/

/-- A bare Lie algebra isomorphism `G.lie ≃ psl₄(K)` (linear + bracket-preserving ONLY;
restrictedness is proved automatically below from `psl4_center_zero`). -/
structure LieIsoPsl4 {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    (G : AffineGroup K A) where
  equiv : G.lie ≃ₗ[K] psl4 K
  map_bracket : ∀ x y : G.lie,
    equiv ((restrictedLieOfGroup G).bracket x y) = (psl4RLie K).bracket (equiv x) (equiv y)

namespace LieIsoPsl4
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} (L : LieIsoPsl4 G)

/-- Automatic restrictedness: since `psl₄(K)` has zero center, EVERY Lie algebra isomorphism
`G.lie ≃ psl₄(K)` is automatically a restricted Lie algebra isomorphism. -/
def restrictedEquiv : RestrictedLie.Equiv (restrictedLieOfGroup G) (psl4RLie K) :=
  RestrictedLie.Equiv.ofCenterZero (psl4_center_zero K) L.equiv L.map_bracket

theorem map_rsq (x : G.lie) : L.equiv (G.rsq x) = (psl4RLie K).rsq (L.equiv x) :=
  L.restrictedEquiv.map_rsq' x

/-- Induced restricted Lie isomorphism `G.lie ≃ g₂(K)`. -/
def g2Equiv : RestrictedLie.Equiv (restrictedLieOfGroup G) (g2RLie K) :=
  L.restrictedEquiv.trans (g2LieIso K).symm

include L in
theorem center_zero (z : G.lie)
    (hz : ∀ w : G.lie, (restrictedLieOfGroup G).bracket z w = 0) : z = 0 := by
  apply L.equiv.injective
  rw [map_zero]
  apply psl4_center_zero K
  intro w
  obtain ⟨u, rfl⟩ := L.equiv.surjective w
  rw [← L.map_bracket, hz u, map_zero]

/-- Canonical surjective restricted Lie homomorphism `(SL4.group K).lie → G.lie` with kernel `K · I`. -/
def sl4ToG : RestrictedLie.Hom (restrictedLieOfGroup (SL4.group K)) (restrictedLieOfGroup G) :=
  L.restrictedEquiv.symm.toHom.comp (sl4GroupToPsl4 K)

theorem sl4ToG_surjective : Function.Surjective L.sl4ToG :=
  L.restrictedEquiv.symm.toLinearEquiv.surjective.comp
    ((projPsl4_surjective K).comp (SL4.lieRestrictedEquiv K).toLinearEquiv.surjective)

theorem sl4ToG_I_lie : L.sl4ToG (SL4.I_lie K) = 0 := by
  change L.restrictedEquiv.symm (projPsl4 K (SL4.lieEquiv K (SL4.I_lie K))) = 0
  rw [SL4.I_lie, (SL4.lieEquiv K).apply_symm_apply]
  have h0 : projPsl4 K (I4 K) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)
  rw [h0, map_zero]

theorem sl4ToG_ker (x : (SL4.group K).lie) :
    L.sl4ToG x = 0 ↔ x ∈ Submodule.span K ({SL4.I_lie K} : Set (SL4.group K).lie) := by
  change L.restrictedEquiv.symm.toLinearEquiv (projPsl4 K (SL4.lieEquiv K x)) = 0 ↔ _
  rw [map_eq_zero_iff _ L.restrictedEquiv.symm.toLinearEquiv.injective]
  change Submodule.Quotient.mk (SL4.lieEquiv K x) = (0 : psl4 K) ↔ _
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    apply (SL4.lieEquiv K).injective
    rw [map_smul, SL4.I_lie, (SL4.lieEquiv K).apply_symm_apply, hc]
  · rintro ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [map_smul, SL4.I_lie, (SL4.lieEquiv K).apply_symm_apply]

/-- Over an algebraically closed char-2 field `K`, every square-zero element of `G.lie` has a
UNIQUE square-zero lift to `(SL4.group K).lie`. -/
theorem unique_squareZero_lift [IsAlgClosed K] (z : G.lie) (hz : G.rsq z = 0) :
    ∃! x : (SL4.group K).lie, (SL4.group K).rsq x = 0 ∧ L.sl4ToG x = z := by
  have hz' : (psl4RLie K).rsq (L.restrictedEquiv z) = 0 := by
    have h := L.restrictedEquiv.map_rsq' z
    change L.restrictedEquiv (G.rsq z) = (psl4RLie K).rsq (L.restrictedEquiv z) at h
    rw [hz, map_zero] at h
    exact h.symm
  obtain ⟨m, ⟨hm_sq, hm_proj⟩, hm_uniq⟩ := psl4_unique_squareZero_lift K (L.restrictedEquiv z) hz'
  refine ⟨(SL4.lieEquiv K).symm m, ⟨?_, ?_⟩, ?_⟩
  · apply (SL4.lieRestrictedEquiv K).toLinearEquiv.injective
    have h := (SL4.lieRestrictedEquiv K).map_rsq' ((SL4.lieEquiv K).symm m)
    change (SL4.lieRestrictedEquiv K).toLinearEquiv ((SL4.group K).rsq ((SL4.lieEquiv K).symm m)) =
      (sl4RLie K).rsq ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm m)) at h
    rw [(SL4.lieEquiv K).apply_symm_apply] at h
    rw [h, map_zero]
    exact Subtype.ext hm_sq
  · change L.restrictedEquiv.symm.toLinearEquiv
      (projPsl4 K ((SL4.lieEquiv K) ((SL4.lieEquiv K).symm m))) = z
    rw [(SL4.lieEquiv K).apply_symm_apply, hm_proj]
    exact L.restrictedEquiv.toLinearEquiv.symm_apply_apply z
  · rintro x ⟨hx_sq, hx_proj⟩
    have hm_eq : SL4.lieEquiv K x = m := by
      apply hm_uniq
      refine ⟨?_, ?_⟩
      · have h := (SL4.lieRestrictedEquiv K).map_rsq' x
        change (SL4.lieEquiv K) ((SL4.group K).rsq x) = (sl4RLie K).rsq (SL4.lieEquiv K x) at h
        rw [hx_sq, map_zero] at h
        exact congrArg Subtype.val h.symm
      · have hp := congrArg L.restrictedEquiv.toLinearEquiv hx_proj
        change L.restrictedEquiv.toLinearEquiv
          (L.restrictedEquiv.toLinearEquiv.symm (projPsl4 K (SL4.lieEquiv K x))) =
          L.restrictedEquiv.toLinearEquiv z at hp
        rw [L.restrictedEquiv.toLinearEquiv.apply_symm_apply] at hp
        exact hp
    exact (SL4.lieEquiv K).injective (hm_eq.trans ((SL4.lieEquiv K).apply_symm_apply m).symm)

variable [Algebra.FiniteType K A]

/-- Graded `K`-algebra isomorphism `G.H ≃ₐ[K] (SL4.group K).H` over ANY char-2 field `K`. -/
def cohomH : G.H ≃ₐ[K] (SL4.group K).H :=
  G.comparison.trans
    ((groupPolyHEquiv G).symm.trans
      ((RestrictedLie.equivPullH L.restrictedEquiv.symm (psl4Basis K) G.lieBasis).trans
        (cohomPsl4ToSl4 K)))

theorem cohomH_apply (x : G.H) :
    L.cohomH x =
      cohomPsl4ToSl4 K
        (RestrictedLie.equivPullH L.restrictedEquiv.symm (psl4Basis K) G.lieBasis
          ((groupPolyHEquiv G).symm (G.comparison x))) := rfl

/-- Graded `K`-algebra isomorphism `G.FirstExt ≃ₐ[K] (SL4.group K).FirstExt` over ANY char-2 field. -/
def cohomExt : G.FirstExt ≃ₐ[K] (SL4.group K).FirstExt :=
  G.barExt.symm.trans (L.cohomH.trans (SL4.group K).barExt)

theorem cohomExt_apply (x : G.FirstExt) :
    L.cohomExt x = (SL4.group K).barExt (L.cohomH (G.barExt.symm x)) := rfl

/-- Pullback of reduced restricted nullcones `G.Cone →ₐ[K] (SL4.group K).Cone`. -/
def pullCone : G.Cone →ₐ[K] (SL4.group K).Cone :=
  (groupPolyConeEquiv (SL4.group K)).toAlgHom.comp
    ((RestrictedLie.pullCone L.sl4ToG (SL4.group K).lieBasis G.lieBasis).comp
      (groupPolyConeEquiv G).symm.toAlgHom)

/-- Factorization of `L.pullCone` through `psl4Cone K` via `L.restrictedEquiv`. -/
theorem pullCone_eq_comp_psl4 (b : G.Cone) :
    L.pullCone b =
      pullConePsl4ToSl4 K
        (RestrictedLie.equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis
          ((groupPolyConeEquiv G).symm b)) := by
  change groupPolyConeEquiv (SL4.group K)
    (RestrictedLie.pullCone (L.restrictedEquiv.symm.toHom.comp (sl4GroupToPsl4 K))
      (SL4.group K).lieBasis G.lieBasis ((groupPolyConeEquiv G).symm b)) = _
  rw [← RestrictedLie.pullCone_comp L.restrictedEquiv.symm.toHom (sl4GroupToPsl4 K)
    (SL4.group K).lieBasis (psl4Basis K) G.lieBasis]
  rfl

theorem cohomH_degree (q : ℕ) (x : G.H) :
    L.cohomH x ∈ (SL4.group K).Hq q ↔ x ∈ G.Hq q := by
  rw [L.cohomH_apply, cohomPsl4ToSl4_degree, RestrictedLie.equivPullH_mem_iff,
    ← groupPolyHEquiv_mem_iff G q ((groupPolyHEquiv G).symm (G.comparison x)),
    (groupPolyHEquiv G).apply_symm_apply, G.comparison_mem_iff]

theorem cohomExt_degree (q : ℕ) (x : G.FirstExt) :
    L.cohomExt x ∈ (SL4.group K).FirstExtq q ↔ x ∈ G.FirstExtq q :=
  mem_iff_of_conj_equiv G.barExt (SL4.group K).barExt L.cohomH
    (G.Hq q) ((SL4.group K).Hq q) (G.FirstExtq q) ((SL4.group K).FirstExtq q)
    (G.barExt_mem_iff q) ((SL4.group K).barExt_mem_iff q) (L.cohomH_degree q) x

/-- `L.cohomH` intertwines evaluation `evalH` with nullcone pullback `L.pullCone`. -/
theorem evalH_cohomH (x : G.H) :
    (SL4.group K).evalH (L.cohomH x) = L.pullCone (G.evalH x) := by
  rw [L.cohomH_apply, evalH_cohomPsl4ToSl4, L.pullCone_eq_comp_psl4]
  apply congrArg (pullConePsl4ToSl4 K)
  change (psl4D K).eval
      (RestrictedLie.pullH L.restrictedEquiv.symm.toHom (psl4Basis K) G.lieBasis
        ((groupPolyHEquiv G).symm (G.comparison x))) = _
  rw [RestrictedLie.eval_pullH]
  change RestrictedLie.equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis _ = _
  apply congrArg (RestrictedLie.equivPullCone L.restrictedEquiv.symm (psl4Basis K) G.lieBasis)
  apply (groupPolyConeEquiv G).injective
  rw [(groupPolyConeEquiv G).apply_symm_apply, ← groupPolyConeEquiv_eval G,
    (groupPolyHEquiv G).apply_symm_apply, ← G.evalH_compare]

/-- `L.cohomExt` intertwines `extEvaluation` with nullcone pullback `L.pullCone`. -/
theorem extEvaluation_cohomExt (redG : G.Reductive) (x : G.FirstExt) :
    ((SL4.reductive K).extEvaluation (L.cohomExt x)).val =
      L.pullCone ((redG.extEvaluation x).val) := by
  obtain ⟨b, rfl⟩ := G.barExt.surjective x
  rw [L.cohomExt_apply, G.barExt.symm_apply_apply,
    (SL4.reductive K).extEvaluation_bar, redG.extEvaluation_bar]
  exact L.evalH_cohomH b

/-- Commutative square `sqMapH_SL4 ∘ L.pullCone = L.cohomH ∘ sqMapH_G` over ANY char-2 field `K`. -/
theorem sqMapH_comm (redG : G.Reductive) (b : G.Cone) :
    sqMapH (SL4.group K) (SL4.reductive K) (L.pullCone b) =
      L.cohomH (sqMapH G redG b) := by
  apply evalH_injective_of_reductive (SL4.group K) (SL4.reductive K)
  rw [evalH_sqMapH, L.evalH_cohomH, evalH_sqMapH, map_pow]

/-- Commutative square `sqMapExt_SL4 ∘ L.pullCone = L.cohomExt ∘ sqMapExt_G`. -/
theorem sqMapExt_comm (redG : G.Reductive) (b : G.Cone) :
    sqMapExt (SL4.group K) (SL4.reductive K) (L.pullCone b) =
      L.cohomExt (sqMapExt G redG b) := by
  change (SL4.group K).barExt (sqMapH (SL4.group K) (SL4.reductive K) (L.pullCone b)) =
    L.cohomExt (G.barExt (sqMapH G redG b))
  rw [L.cohomExt_apply, G.barExt.symm_apply_apply, L.sqMapH_comm redG]

/-- Pullback of reduced nullcones `G.Cone →ₐ[K] (SL4.group K).Cone` is injective over ANY
char-2 field `K` whenever `G` is reductive. -/
theorem pullCone_injective (redG : G.Reductive) : Function.Injective L.pullCone := by
  intro a b hab
  have h1 : L.cohomH (sqMapH G redG a) = L.cohomH (sqMapH G redG b) := by
    rw [← L.sqMapH_comm redG a, ← L.sqMapH_comm redG b, hab]
  exact sqMapH_injective G redG (L.cohomH.injective h1)

/-- For ANY connected reductive group `G` of type `G₂` over algebraically closed char-2 `K`
equipped with ANY Lie algebra isomorphism `G.lie ≃ psl₄(K)`:
`[Frac k[N_{SL₄}] : Frac k[N_G]] = 2` (from `4 = [Frac H_G : k(N_G)²]` vs `2 = [Frac H_{SL₄} : k(N_{SL₄})²]`). -/
theorem pullCone_field_degree [IsAlgClosed K] (redG : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (sc : SimplyConnected ht) :
    letI : IsDomain G.Cone := reductive_cone_isDomain G redG F d
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    Degree.degree L.pullCone.toRingHom (L.pullCone_injective redG) = 2 := by
  let := reductive_cone_isDomain G redG F d
  let := reductive_H_isDomain G redG F d
  let := SL4.cone_isDomain K
  let := SL4.H_isDomain K
  exact degree_left_of_comm_square
    L.pullCone.toRingHom (L.pullCone_injective redG)
    (sqMapH G redG) (sqMapH_injective G redG)
    (sqMapH (SL4.group K) (SL4.reductive K)) (sqMapH_injective (SL4.group K) (SL4.reductive K))
    L.cohomH.toRingHom (algEquiv_toRingHom_injective L.cohomH)
    (algEquiv_toRingHom_surjective L.cohomH)
    (fun b => by
      rw [algHom_toRingHom_apply, algEquiv_toRingHom_apply]
      exact L.sqMapH_comm redG b)
    (typeG2_sqMapH_field_degree redG ht sc)
    (SL4.sqMapH_field_degree K)

theorem pullCone_field_degree_of_isAdjoint [IsAlgClosed K] (redG : G.Reductive)
    {F : G.Flag} {d : F.Data} (ht : HasType d typeG2) (hadj : IsAdjoint d) :
    letI : IsDomain G.Cone := reductive_cone_isDomain G redG F d
    letI : IsDomain (SL4.group K).Cone := SL4.cone_isDomain K
    Degree.degree L.pullCone.toRingHom (L.pullCone_injective redG) = 2 := by
  obtain ⟨sc⟩ := (simplyConnected_iff_isAdjoint_G2 redG ht).mpr hadj
  exact L.pullCone_field_degree redG ht sc

end LieIsoPsl4

end
end CharTwo.G2SL4
