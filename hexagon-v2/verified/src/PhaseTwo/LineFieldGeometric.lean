import PhaseTwo.LineFieldGround

/-! # Characterization by all scalar values after extending to a closed field -/
namespace PhaseTwo.LineField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
open SquarePair
variable (red : G.Reductive) (x : Null G)
variable (L : Type) [Field L] [Algebra K L] [CharP L 2]
variable (φ : (additiveLine K).Hom G)

theorem canonical_geometric_iff [IsAlgClosed L] :
    Canonical red x φ ↔ ∀ t : L,
      φ.point (linePoint K t) = G.restrictPoint L L
        (line (red.extendField L) (extendNull red L x) t) := by
  obtain ⟨ψ,hψ,_⟩ := canonical_closed (red.extendField L) (extendNull red L x)
  have he := (canonical_closed_iff _ _ ψ).mp hψ
  constructor
  · intro h t
    rw [← he]
    exact specialize_over (compare_pull red x L hψ h) t
  intro h
  apply (canonical_iff red x φ).mpr
  intro a
  have e : (φ.pull a).map (algebraMap K L) = ψ.pull ((1 : L) ⊗ₜ[K] a) := by
    apply Polynomial.funext
    intro t
    have ht := h t
    rw [← he] at ht
    have hv := congrArg (fun p : G.Point L => p.eval a) ht
    change (φ.point (linePoint K t)).eval a = (G.restrictPoint L L (ψ.point (linePoint L t))).eval a at hv
    rw [Hom.point_eval,G.restrictPoint_eval,Hom.point_eval] at hv
    rw [eval_map]
    exact hv
  apply Polynomial.map_injective _ (algebraMap K L).injective
  rw [Polynomial.map_pow,e,ray_map red L,forward_field,G.scalarI_restrict]
  exact (canonical_iff _ _ ψ).mp hψ _

theorem all_values [IsAlgClosed L] :
    (∃! φ : (additiveLine K).Hom G, ∀ t : L,
      φ.point (linePoint K t) = G.restrictPoint L L
        (line (red.extendField L) (extendNull red L x) t)) ↔ field red x = ⊥ := by
  rw [trivial_iff]
  simp only [canonical_geometric_iff red x L]

theorem over_perfect [PerfectRing L 2] (h : Canonical red x φ) (t : L) :
    φ.point (linePoint K t) = G.restrictPoint L L
      (exp (red.extendField L) (scale (extendNull red L x) t)).val := by
  obtain ⟨ψ,hψ,_⟩ := exists_perfect (red.extendField L) (extendNull red L x)
  rw [← exp_line _ _ hψ]
  exact specialize_over (compare_pull red x L hψ h) t

theorem exp_base [PerfectRing K 2] [PerfectRing L 2] :
    base L (exp red x).val =
      G.restrictPoint L L (exp (red.extendField L) (extendNull red L x)).val := by
  obtain ⟨ψ,hψ,_⟩ := exists_perfect red x
  have one {F C : Type} [Field F] [CharP F 2] [CommRing C] [Algebra F C] [Algebra.FiniteType F C]
      {H : AffineGroup F C} (v : Null H) : scale v 1 = v :=
    Subtype.ext (one_smul F v.val)
  have hk := exp_line red x hψ 1
  have hl := over_perfect red x L ψ hψ 1
  rw [one] at hk hl
  rw [← hk,← hl]
  change Point.extend (Algebra.ofId K L) (ψ.point (linePoint K (1 : K))) = _
  rw [map_linePoint,map_one]

end
end PhaseTwo.LineField
