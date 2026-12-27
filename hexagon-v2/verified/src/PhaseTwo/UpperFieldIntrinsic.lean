import PhaseTwo.UpperFieldSubgroup

/-! # Reading the comparison on an arbitrary geometric flag of the relative twist -/

noncomputable section
namespace PhaseTwo.UpperField
open CharTwo CharTwo.AffineGroup CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 590000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {H : AffineGroup K B}
    {r : ℕ}
variable {L : Type} [Field L] [Algebra K L] [CharP K 2] [CharP L 2] [IsAlgClosed L]
    [Algebra.FiniteType K A]
open HeightField
variable (red : G.Reductive) {v : H.Hom G.frobeniusTwist}
    (P : (G.frobeniusTwist.extendField L).Flag)

/-- The flag of the ordinary geometric group corresponding to the marked
flag on the geometric Frobenius twist. -/
abbrev ordinaryFlag := (frobTransport red L).symm.flag P

theorem ordinary_upper (z : (G.frobeniusTwist.extendField L).Point L) :
    z ∈ P.U ↔ ∃ g ∈ (ordinaryFlag red P).U, (G.relativeFrobenius.scalarExtension L).point g = z := by
  let p := frobTransport red L
  constructor
  · intro h
    exact ⟨p.symm.points z,(p.symm.flag_upper P z).mpr h,p.points.apply_symm_apply z⟩
  rintro ⟨g,hg,rfl⟩
  apply (p.symm.flag_upper P (p.points g)).mp
  change p.points.symm (p.points g) ∈ _
  rw [MulEquiv.symm_apply_apply]
  exact hg

theorem upper_iff :
    Upper v (ordinaryFlag red P) ↔
      (H.extendField L).separating ∧
      (((v.scalarExtension L).point (R := L)).range : Set ((G.frobeniusTwist.extendField L).Point L))
        = P.U := by
  constructor
  · intro u
    exact ⟨u.sep, Set.ext fun z => (u.image z).trans (ordinary_upper red P z).symm⟩
  rintro ⟨h,e⟩
  refine ⟨h,fun z => ?_⟩
  exact (Set.ext_iff.mp e z).trans (ordinary_upper red P z)

/-- Ordinary evaluation of a split-torus parameter after base change. -/
def parameter (K : Type) [Field K] [Algebra K L] (t : TorusPoints L r) :
    ((splitTorus K r).extendField L).Point L :=
  ((splitTorus K r).restrictPoint L L).symm ⟨SplitMap.eval K t⟩

theorem ordinary_chart (t : TorusPoints L P.rank) :
    (G.relativeFrobenius.scalarExtension L).point ((ordinaryFlag red P).T.τ t) = P.T.τ (t * t) := by
  let p := frobTransport red L
  rw [← tuple_frob]
  change p.points ((p.symm.flag P).T.τ t) = _
  have h := p.symm.flag_chart P (tuple (frobeniusEquiv L 2) t)
  change (p.symm.flag P).T.τ ((tuple (frobeniusEquiv L 2)).symm _) = p.points.symm _ at h
  rw [MulEquiv.symm_apply_apply] at h
  rw [h,MulEquiv.apply_symm_apply]

theorem matches_iff {σ : (splitTorus K P.rank).Hom G.frobeniusTwist} :
    Matches (ordinaryFlag red P) σ ↔
      ∀ t, (σ.scalarExtension L).point (parameter K t) = P.T.τ t := by
  constructor
  · intro h t
    obtain ⟨s,rfl⟩ := tuple_squared t
    exact (h s).trans (ordinary_chart red P s)
  intro h t
  exact (h (t*t)).trans (ordinary_chart red P t).symm

end PhaseTwo.UpperField
