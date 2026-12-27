import PhaseTwo.NormalSplitSections
import PhaseTwo.UpperFieldInduction
import PhaseTwo.UpperFieldOpposite
import PhaseTwo.UpperFieldValues

/-! # The opposite Borel over the ground field for an ordinary split torus -/

noncomputable section
namespace PhaseTwo.NormalSplit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K L A B U : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B] [CommRing U] [Algebra L U]
    {G : AffineGroup K A} {X : G.AlgebraAction B} {Y : (G.extendField L).AlgebraAction U}
    {F : (G.extendField L).Flag} {d : F.Data} {σ : (splitTorus K F.rank).Hom G}
    {f : B →+* U} (hb : Scalar.Extends K L f)
    (hx : ∀ b, Y.ρ (f b) = hb.coactionMap A (X.ρ b))
    (hs : ∀ t, (σ.scalarExtension L).point (UpperField.parameter K t) = F.T.τ t)

open UpperField HeightField
variable [Algebra.FiniteType K A] [CharP L 2] [IsAlgClosed L]
    (red : G.Reductive) (d : F.Data)

include hs red

theorem lower_ideal :
    (groundIdeal σ (-d.twiceRho)).map (Scalar.incl K L A) =
      Hull.ideal (F.T.rising (-d.twiceRho)) :=
  ground_hull (fun t => hs (t*t)) red.smooth (-d.twiceRho)

def lower : G.SubgroupEquations := descend (lower_ideal hs red d)

theorem lower_base (S : Type) [CommRing S] [Algebra L S] :
    (((lower hs red d).incl.scalarExtension L).point (R := S)).range =
      ((Hull.incl (F.T.rising (-d.twiceRho))).point (R := S)).range :=
  descend_extension (lower_ideal hs red d) S

theorem lower_smooth : (lower hs red d).scheme.Smooth :=
  descend_smooth (lower_ideal hs red d) (F.T.rising_connected _)

theorem lower_sep : ((lower hs red d).scheme.extendField L).separating := by
  let := (lower hs red d).immersion.finite_type
  exact separating_of_smooth _ (Smooth.extendField (G := (lower hs red d).scheme) L
    (lower_smooth hs red d))

theorem lower_image (x : (G.extendField L).Point L) :
    x ∈ (((lower hs red d).incl.scalarExtension L).point (R := L)).range ↔ x ∈ F.Uminus := by
  rw [lower_base hs red d,Hull.rational _ (Torus.rising_closed _ _),
    (d.radicals (red.extendField L)).2]
  rfl

omit red [Algebra.FiniteType K A] in
theorem torus_base (S : Type) [CommRing S] [Algebra L S] :
    ((σ.scalarExtension L).point (R := S)).range =
      ((Hull.incl F.T.τ.range).point (R := S)).range := by
  let := splitTorus_finiteType K F.rank
  have sep := ((splitTorus K F.rank).extendField L).separating_of_smooth
    (Smooth.extendField (G := splitTorus K F.rank) L (splitTorus_smooth K F.rank))
  have e : ((σ.scalarExtension L).point (R := L)).range = F.T.τ.range := by
    apply Subgroup.ext
    intro x
    constructor
    · rintro ⟨p,rfl⟩
      obtain ⟨t,rfl⟩ := parameter_onto K p
      exact ⟨_,(hs t).symm⟩
    rintro ⟨t,rfl⟩
    exact ⟨_,hs t⟩
  rw [(ABReview.closed_scalar L (of_geometric_chart F.maximal hs).1).image_hull sep,e]

theorem lower_pair :
    Decomposes (σ.scalarExtension L) ((lower hs red d).incl.scalarExtension L) F.minus := by
  rw [(d.halves (red.extendField L)).2]
  exact (half_decomposition _ _).transfer (ABReview.closed_scalar L (of_geometric_chart F.maximal hs).1)
    (ABReview.closed_scalar L (lower hs red d).immersion) (torus_base hs)
    (lower_base hs red d)

theorem lower_normal : Normalizes σ (lower hs red d).incl :=
  (half_normalizes _ _ (torus_base hs) (lower_base hs red d)).descend
    (lower hs red d).immersion

abbrev minus := (lower_pair hs red d).subgroup

theorem minus_smooth : (minus hs red d).scheme.Smooth :=
  descend_smooth (lower_pair hs red d).ground_ideal F.negative.1.2.1

theorem minus_borel : ((minus hs red d).incl.scalarExtension L).SchemeBorel :=
  borel_over _ (minus hs red d).immersion (minus_smooth hs red d)
    F.negative ((lower_pair hs red d).base L)

end PhaseTwo.NormalSplit
