import PhaseTwo.ManuscriptLatePfDomain

/-! # Proposition 12.1, the exact ideal of relations on principal minors -/
namespace PhaseTwo.ManuscriptLate.Pf
noncomputable section
open Finset Minors Minors.Grass
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 930000
variable {α β R S K : Type} [DecidableEq α] [DecidableEq β]
    [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R}
variable {Z : Mat n R} {I H : Col n}
variable (K) [CharP K 2]

abbrev ordinary (n r : ℕ) : Mat n (Minors.RankRing K n r) :=
  Symplectic.value (Minors.proj K n r)

omit [CharP K 2] in
theorem ordinary_facts (n r : ℕ) :
    (ordinary K n r).transpose = ordinary K n r ∧
      ordinary K n r * sympJ _ n * ordinary K n r = 0 ∧ Cut r (ordinary K n r) :=
  (Minors.rank_test (Minors.proj K n r)).mp
    (fun _ ha => Ideal.Quotient.eq_zero_iff_mem.mpr ha)

omit [CharP K 2] in
theorem eval_comp [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (P : Mat n R)
    (v : Letter n → R) :
    φ.comp (evaluation K P v) = evaluation K (P.map φ) (fun i => φ (v i)) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,evaluation,MvPolynomial.aeval_X,evaluation,MvPolynomial.aeval_X]
  cases i <;> rfl

omit [CharP K 2] in
theorem point_map [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (Z : Mat n R) :
    (pointP Z).map φ = pointP (Z.map φ) := by
  ext i j
  simp [pointP]

omit [CharP K 2] in
theorem vector_point_map [Algebra K R] [Algebra K S] (φ : R →ₐ[K] S) (Z : Mat n R) (alt : Bool) :
    (fun i => φ (pointV Z alt i)) = pointV (Z.map φ) alt := by
  cases alt
  · rfl
  funext i
  exact map_zero φ

def principalMap (n r : ℕ) (alt : Bool) : Polys K n →ₐ[K] Minors.RankRing K n r :=
  evaluation K (pointP (ordinary K n r)) (pointV (ordinary K n r) alt)

theorem frame_ordinary (n r : ℕ) :
    (ordinary K n r).map (frameMap K n r) = witness K n r :=
  Matrix.ext fun i j => CharTwo.AffineGroup.Representation.evalMatrix_X (K := K) (witness K n r) i j

theorem principal_kernel (n r : ℕ) (alt : Bool) :
    RingHom.ker (principalMap K n r alt).toRingHom = rankIdeal K n r alt := by
  have he : (frameMap K n r).comp (principalMap K n r alt) = frame K n r alt := by
    rw [principalMap,eval_comp,point_map,vector_point_map,frame_ordinary]
    rfl
  rw [← frame_kernel,← he]
  ext x
  change principalMap K n r alt x = 0 ↔ frameMap K n r (principalMap K n r alt x) = 0
  exact ⟨fun hx => by rw [hx,map_zero],fun hx => frame_injective K n r (hx.trans (map_zero _).symm)⟩

theorem full_kernel (n : ℕ) :
    RingHom.ker (principalMap K n n false).toRingHom = presentation K n := by
  rw [principal_kernel,full_rank]

theorem principal_product {alt : Bool} (t : Tableau n r alt) :
    principalMap K n r alt (productAt (spGenP K n) (spGenV K n) t) =
      Minors.productAt (ordinary K n r) (double t) := by
  let := ordinary_domain K n r
  let := charP_of_injective_algebraMap (algebraMap K (Minors.RankRing K n r)).injective 2
  have hp := (ordinary_facts K n r).1
  have he := val_map (generic K n) (spGenV K n) (principalMap K n r alt).toRingHom t.val
  simp only [AlgHom.toRingHom_eq_coe,AlgHom.coe_toRingHom,principalMap,eval_p (point_alt hp),eval_v] at he
  exact he.trans (word_entry hp alt t.val (fun I hi => (t.property.allowed I hi).2.2))

end
end PhaseTwo.ManuscriptLate.Pf
