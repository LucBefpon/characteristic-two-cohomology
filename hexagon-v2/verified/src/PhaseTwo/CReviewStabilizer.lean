import PhaseTwo.CAlgebra

/-!
# The actual orbit differentials and stabilizer schemes on paired closures
-/

noncomputable section
namespace PhaseTwo.CReview

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Symbol
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 150000

universe u
variable {K A B C : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {J L : Finset F.P}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {f : B →ₐ[K] C}
    {P : d.Λ → Prop} {T U : Submodule K B}

open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.OrbitRank Module

variable {y : B →ₐ[K] K} {z : C →ₐ[K] K}

omit [CharP K 2] in
/-- Passing to the actual orbit closure leaves the stabilizer ideal unchanged
even before reduction. -/
theorem stabilizer_model (sep : G.separating) (h : Orbit.Model X y Y z f) :
    (Y.schemeStabilizer z).ideal = (X.schemeStabilizer y).ideal := by
  apply congrArg (Ideal.span : Set A → Ideal A)
  apply Set.ext
  intro a
  constructor
  · rintro ⟨b,rfl⟩
    obtain ⟨c,rfl⟩ := h.onto b
    exact ⟨c,by simp only [compare_pull sep h.equiv h.base,h.base]⟩
  rintro ⟨c,rfl⟩
  exact ⟨f c,by simp only [compare_pull sep h.equiv h.base,h.base]⟩

omit [CharP K 2] in
/-- Codomain given by derivations at the marked point. -/
def orbitTangent (X : G.AlgebraAction B) (y : B →ₐ[K] K) :
    G.lie →ₗ[K] tangentSpace y :=
  (X.orbitDifferential y).codRestrict _ (fun v => X.orbitDifferential_mul y v)

/-- The convention for the rational action differentiates inversion.
In characteristic two this differential is the identity. -/
theorem orbitTangent_apply (X : G.AlgebraAction B) (y : B →ₐ[K] K) (v : G.lie) (a : B) :
    (orbitTangent X y v).val a = v.val.lin (X.orbitAt y a) := by
  change X.orbitDifferential y v a = _
  rw [X.orbitDifferential_inverse,Cartier.tangent_inv]

theorem orbit_ker_model (sep : G.separating) (h : Orbit.Model X y Y z f) :
    (orbitTangent Y z).ker = (X.orbitDifferential y).ker := by
  apply Submodule.ext
  intro v
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  constructor
  · intro h₀
    apply LinearMap.ext
    intro a
    rw [X.orbitDifferential_inverse,Cartier.tangent_inv,← compare_pull sep h.equiv h.base,
      ← orbitTangent_apply,h₀]
    rfl
  intro h₀
  apply Subtype.ext
  apply LinearMap.ext
  intro b
  obtain ⟨a,rfl⟩ := h.onto b
  rw [orbitTangent_apply,compare_pull sep h.equiv h.base,← orbitTangent_apply]
  exact DFunLike.congr_fun h₀ a

theorem rank_model [Algebra.FiniteType K A] (sep : G.separating) (h : Orbit.Model X y Y z f) :
    finrank K (orbitTangent Y z).range = finrank K (X.orbitDifferential y).range := by
  let := G.finite_lie
  exact OrbitRank.sameRank (K := K) (V := ↥G.lie)
    (C := ↥(tangentSpace z)) (W := Module.Dual K B)
    (orbit_ker_model sep h)

variable [IsAlgClosed K] [Algebra.FiniteType K A]

theorem orbit_ranks (red : G.Reductive) (x : Null G) :
    finrank K (orbitTangent (groupAction red x) (groupPoint red x)).range =
      finrank K (orbitTangent (lieAct red x) (atRep x.property)).range := by
  let sep := G.separating_of_smooth red.smooth
  exact (rank_model sep (group_model red x)).trans
    ((orbit_differential_rank red x).trans (rank_model sep (cone_model red.smooth x.property)).symm)

omit [IsAlgClosed K] in
/-- The orbit morphism to the closure, at any argument of the group. -/
theorem differential_model (sep : G.separating) (h : Orbit.Model X y Y z f) (g : G.Point K) :
    finrank K (OrbitRank.differential (Y.orbitAt z) g.eval).range =
      finrank K (X.orbitDifferential y).range := by
  let := G.finite_lie
  have h₀ : (Y.orbitDifferential z).ker = (X.orbitDifferential y).ker := by
    rw [← orbit_ker_model sep h]
    apply Submodule.ext
    intro v
    rw [LinearMap.mem_ker,LinearMap.mem_ker]
    exact ⟨fun hv => Subtype.ext hv,fun hv => congrArg Subtype.val hv⟩
  exact (OrbitRank.differential_group Y z g).trans (OrbitRank.sameRank
    (K := K) (V := ↥G.lie) (C := Module.Dual K C) (W := Module.Dual K B) h₀)

/-- Arbitrary group representative of the paired orbit, arbitrary arguments of
both orbit maps, and arbitrary coordinate presentation of the group closure. -/
theorem differential_ranks (red : G.Reductive) (x : Null G) {u : G.Point K}
    (hu : u^2 = 1) (hc : IsConj (expPoint red x).val u)
    {p : G.Involutions →ₐ[K] C} (h : Orbit.Model (G.involutionAction red.smooth)
      (involutionEval u hu) Y z p) (g g' : G.Point K) :
    finrank K (OrbitRank.differential (Y.orbitAt z) g.eval).range =
    finrank K (OrbitRank.differential ((lieAct red x).orbitAt (atRep x.property)) g'.eval).range := by
  let sep := G.separating_of_smooth red.smooth
  exact (differential_model sep h g).trans
    ((involution_rank_conjugate red.smooth hu (expPoint red x).property hc.symm).trans
      ((orbit_differential_rank red x).trans
        (differential_model sep (cone_model red.smooth x.property) g').symm))

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2] in
theorem hull_map {R : Type} [CommRing R] [Algebra K R] {x : G.Point R}
    {H J : Subgroup (G.Point K)} (φ : G.Hom G)
    (hφ : ∀ g ∈ H, φ.point g ∈ J) (hx : Hull.ideal H ≤ RingHom.ker x.eval) :
    Hull.ideal J ≤ RingHom.ker (φ.point x).eval := by
  intro a ha
  apply hx (show φ.pull a ∈ Hull.ideal H from fun g hg => ha _ (hφ g hg))

omit [IsAlgClosed K] in
theorem stabilizer_map (red : G.Reductive) {x y : G.Point K} (hx : x^2 = 1)
    (hy : y^2 = 1) (φ : G.Hom G) (he : φ.point x = y) :
    ∀ g ∈ (G.involutionAction red.smooth).stabilizer (involutionEval x hx),
      φ.point g ∈ (G.involutionAction red.smooth).stabilizer (involutionEval y hy) := by
  intro g hg
  rw [mem_involution_stabilizer_iff] at hg ⊢
  rw [← he,← map_inv,← map_mul,← map_mul,hg]

/-- A single conjugator carries the reduced stabilizer to that of any
representative of the paired orbit on all commutative test rings. -/
theorem reduced_conjugate (red : G.Reductive) (x : Null G) {y : G.Point K}
    (hy : y^2 = 1) (h : IsConj (expPoint red x).val y) :
    ∃ g : G.Point K, g⁻¹ * (expPoint red x).val * g = y ∧
      ∀ (R : Type) [CommRing R] [Algebra K R] (t : G.Point R),
        ((G.coneAction red.smooth).schemeStabilizer
          (coneEval x.val x.property)).ideal.radical ≤ RingHom.ker t.eval ↔
        ((G.involutionAction red.smooth).schemeStabilizer
          (involutionEval y hy)).ideal.radical ≤
          RingHom.ker ((base R g)⁻¹ * t * base R g).eval := by
  obtain ⟨k,hk⟩ := isConj_iff.mp h
  have h₁ : (conjugate k⁻¹).point (expPoint red x).val = y := by
    rw [conjugate_at,inv_inv,hk]
  have h₂ : (conjugate k).point y = (expPoint red x).val := by
    rw [conjugate_at,← hk]; group
  refine ⟨k⁻¹,by rw [inv_inv,hk],?_⟩
  intro R _ _ t
  rw [stabilizer_radical,stabilizer_radical,← stabilizer_pair red x,atE,
    ← conjugate_point]
  constructor
  · exact hull_map _ (stabilizer_map red (expPoint red x).property hy _ h₁)
  intro ht
  have hm := hull_map _ (stabilizer_map red hy (expPoint red x).property _ h₂) ht
  have hc : (conjugate k).point ((conjugate k⁻¹).point t) = t := by
    rw [conjugate_point,conjugate_point,base_inv]; group
  rw [hc] at hm
  exact hm


end PhaseTwo.CReview
end
