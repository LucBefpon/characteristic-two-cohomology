import EvePicard
import PhaseTwo.DerivedCoverPrincipal
import PhaseTwo.DerivedCoverCenterRoot

/-!
# Reading the canonical character in simple-coroot coordinates

Cancel squares only over the field. Prove equality of Laurent polynomials
on the full torus before evaluating them on infinitesimal kernel points.
-/

namespace EvePicard
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.FaceData
open _root_.PhaseTwo.DerivedCover
open _root_.PhaseTwo.ManuscriptPicard _root_.PhaseTwo.ManuscriptPicard.Labels
open _root_.PhaseTwo.ManuscriptOrbit.Translation (minus minus_iff)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option synthInstance.maxHeartbeats 160000

variable {K A C : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [CommRing C] [Algebra K C] [Algebra.FiniteType K C]
    {Y : AffineGroup K A} {G : AffineGroup K C} {ρ : Y.Hom (Der G)}
    {H : G.Flag} {d : H.Data} {F : Y.Flag} {q : F.Data} {j : H.P →ₗ[ℤ] F.P} {κ : F.P}

/-- The half-sum character is the product of the based coordinates, even
when the compatible flag uses a different parametrization of the torus. -/
theorem weyl_value (red : G.Reductive) (b : Based d ρ) (h : Compatible ρ d q j)
    (hκ : (2 : ℤ) • κ = ∑ r ∈ q.roots, r)
    (R : Type) [CommRing R] [Algebra K R] (z : Node d → Rˣ) :
    (b.coroot R z).eval (F.T.charLift κ) = (↑(∏ i, z i) : R) := by
  let e := Fintype.equivFin (Node d)
  let μ : CharTwo.Lattice (Fintype.card (Node d)) := fun _ => 1
  let ones : Node d → ℤ := fun _ => 1
  obtain ⟨hs,hd,_⟩ := reductive_root_hypotheses d red
  have hr : restriction d (∑ r ∈ d.roots, r) = ones + ones := by
    funext i
    exact pair_sum_roots_simple hs hd i.property
  have hL : b.T.splitMap.pull (F.T.charLift κ) = b.T.splitMap.pull (b.T.charLift μ) := by
    apply SplitMap.laurent_ext
    intro t
    have ht := b.over t
    rw [scTorusMap,MonoidHom.comp_apply,H.T.splitMap_ground] at ht
    obtain ⟨s,hs'⟩ := (h.torus (b.T.τ t)).mpr ⟨_,ht.symm⟩
    have hu : pullPoints K j s = corootProduct d K (t ∘ e) := by
      apply H.T.injective
      rw [← h.restricts s,hs']
      exact ht
    have hp : (monomials (t ∘ e) ones).toMul = character μ t := by
      change (∑ i : Node d, (1 : ℤ) • Additive.ofMul (t (e i))).toMul = ∏ i, t i ^ (1 : ℤ)
      simp only [one_smul,toMul_sum,zpow_one]
      exact Fintype.prod_equiv e _ _ (fun _ => rfl)
    have he : character κ s ^ 2 = character μ t ^ 2 := by
      rw [pow_two,pow_two,← character_add,← two_zsmul,hκ,← h.sum,← character_pull,
        hu,coroot_character,hr,map_add]
      exact congrArg₂ (· * ·) hp hp
    rw [← b.T.splitMap.hom_eval,← b.T.splitMap.hom_eval,b.T.splitMap_ground,
      b.T.charLift_eval,← hs',F.T.charLift_eval]
    apply frobenius_inj K 2
    rw [frobenius_def,frobenius_def,← Units.val_pow_eq_pow_val,← Units.val_pow_eq_pow_val,he]
  change (b.T.splitMap.hom R (z ∘ e.symm)).eval (F.T.charLift κ) = _
  rw [b.T.splitMap.hom_eval,hL,← b.T.splitMap.hom_eval,char_test,monomial_test]
  apply congrArg (fun a : Rˣ => (a : R))
  change (∏ i, z (e.symm i) ^ (1 : ℤ)) = ∏ i, z i
  simp only [zpow_one]
  exact Fintype.prod_equiv e.symm _ _ (fun _ => rfl)

/-- On the actual translating subgroup the all-algebra character test is
equivalent to a product in the unique simple-coroot coordinates of each point. -/
theorem coordinate_test (red : G.Reductive) (b : Based d ρ) (h : Compatible ρ d q j)
    (hκ : (2 : ℤ) • κ = ∑ r ∈ q.roots, r)
    (ht : ∀ (R : Type) [CommRing R] [Algebra K R],
      (b.T.splitMap.hom R).range = (F.T.splitMap.hom R).range)
    {v : F.P ≃ₗ[ℤ] F.P} {U : Y.SubgroupEquations}
    (hU : ∀ (R : Type) [CommRing R] [Algebra K R], U.points R = minus ρ F v R)
    (χ : U.scheme.Hom (splitTorus K 1)) :
    (∀ (R : Type) [CommRing R] [Algebra K R] (z : U.scheme.Point R),
      (SpringerCharacterModel.units K R (χ.point z) : R) = (U.incl.point z).eval (F.T.charLift κ)) ↔
    ∀ (R : Type) [CommRing R] [Algebra K R] (z : U.scheme.Point R),
      ∃! t : Node d → Rˣ, b.coroot R t = U.incl.point z ∧
        SpringerCharacterModel.units K R (χ.point z) = ∏ i, t i := by
  constructor
  · intro hc R _ _ z
    have hz : U.incl.point z ∈ U.points R := by rw [← U.range]; exact ⟨z,rfl⟩
    rw [hU R,minus_iff] at hz
    have hm : U.incl.point z ∈ (b.coroot R).range := by
      rw [b.coroot_range,ht R]
      obtain ⟨u,_,hu⟩ := hz.2
      exact ⟨u,hu⟩
    obtain ⟨t,he⟩ := hm
    refine ⟨t,⟨he,?_⟩,fun u hu => b.coroot_injective R (hu.1.trans he.symm)⟩
    apply Units.ext
    rw [hc R z,← he,weyl_value red b h hκ]
  intro hc R _ _ z
  obtain ⟨t,⟨he,hχ⟩,_⟩ := hc R z
  rw [hχ,← he,weyl_value red b h hκ]

#print axioms weyl_value
#print axioms coordinate_test
end EvePicard
