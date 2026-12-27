import PhaseTwo.OrbitFieldMarkedPairLabels

/-! Equality of rational orbit ideals detects geometric conjugacy over an arbitrary ground field. -/
namespace PhaseTwo.OrbitFieldMarkedPair
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.Extension.Rigidity CharTwo.Extension.RootWeights CharTwo.Extension.FixedVector
open CharTwo.Extension.FixedVectorOrbit CharTwo.Extension.Integration
open HeightConjugate KernelField LineField OrbitField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 960000
open CharTwo.Extension.OrbitGeometry CharTwo.AstraSprint
open OrbitFieldStabilizer
variable {K A L : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive)
open CharTwo.Extension.TangentAndRees
variable (D : Type) [Field D] [Algebra K D] [CharP D 2] [IsAlgClosed D]

theorem cone_conjugate_iff (p q : Null G) :
    coneIdealAt red p = coneIdealAt red q ↔
      ∃ g, extendNull red D q = tr (extendNull red D p) g := by
  constructor
  · intro h
    have h₁ := (cone_form (L := D) red p).partner
    have h₂ := (cone_form (L := D) red q).partner
    rw [h] at h₁
    have hc := group_conjugate (red.extendField D) (expPoint _ _) (expPoint _ _)
      (h₁.symm.trans h₂)
    obtain ⟨g,hg⟩ := isConj_iff.mp hc
    exact ⟨g,(expEquiv (red.extendField D)).injective
      (Subtype.ext (hg.symm.trans (expPoint_equivariant _ g _).symm))⟩
  rintro ⟨g,hg⟩
  have he : (extendNull red D q).val = localAd g (KernelField.vector D p.val) := by
    rw [hg,← vector_null D red p]
    rfl
  exact (cone_rep red he).choose_spec.eq (cone_form red q)

theorem group_conjugate_iff (u v : Invol G) :
    groupIdealAt red u = groupIdealAt red v ↔ IsConj (extendPoint D u.val) (extendPoint D v.val) := by
  constructor
  · intro h
    apply group_conjugate (red.extendField D) (extendGroup D u) (extendGroup D v)
    exact (group_map red u).symm.trans ((congrArg (Ideal.map (G.scalarI D)) h).trans (group_map red v))
  intro h
  obtain ⟨z,hz⟩ := (expEquiv (red.extendField D)).surjective (extendGroup D u)
  have he : (expPoint (red.extendField D) z).val = extendPoint D u.val := congrArg Subtype.val hz
  have hu : IsConj (expPoint (red.extendField D) z).val (extendPoint D u.val) := he ▸ IsConj.refl _
  exact (group_rep red hu).choose_spec.eq (group_rep red (hu.trans h)).choose_spec

end
end PhaseTwo.OrbitFieldMarkedPair
