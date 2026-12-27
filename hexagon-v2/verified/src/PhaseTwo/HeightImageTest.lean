import PhaseTwo.HeightImageConnected
import CharTwo.BarFunctorScalar

/-! # Transfer of geometric image tests to the original ground field -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightGraded HeightField FrobeniusAction CohomologyHeight

section
variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {C D : Type} [CommRing C] [Algebra L C] [CommRing D] [Algebra L D]
    {V : Increasing K R} {W : Increasing K S} {M : Increasing L C} {N : Increasing L D}
    {f : R →ₐ[K] S} {g : C →ₐ[L] D} {j : R →+* C} {k : S →+* D}
    {U : Increasing L (Untwist L C)}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data} {X : G'.AlgebraAction (Untwist L D)}

theorem read_criterion (a : Base V M j) (b : Base W N k)
    (he : ∀ x, g (j x) = k (f x)) (p : V.Preserves W f)
    (hu : ∀ m, U.space m = Untwist.sub (M.space m))
    (ht : ∀ m, (d.heightFiltration X).space m = Untwist.sub (N.space m))
    (q : U.Preserves (d.heightFiltration X) (Untwist.extend g)) (E : d.HeightIso X)
    (P : d.Cartan → Prop) (hP : ∀ y, y ∈ q.grMap.range ↔ P (E.equiv y)) (z : W.Gr) :
    z ∈ p.grMap.range ↔ P (read b ht E z) :=
  (compare_range a b he p hu ht q z).trans (hP _)
end

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] (redH : H.Reductive)
    (d : F.Data)

theorem layers_Ext (m : ℤ) :
    (d.heightFiltration (H.extUntwist redH.smooth)).space m =
      Untwist.sub ((CohomologyHeight.H redH).space m) :=
  height_layers redH d H.extAction
    ((H.extAction.frobenius_factor_iff redH.smooth).mpr (H.extAction_frobenius redH.smooth)) m

theorem layers_T (m : ℤ) :
    (d.heightFiltration (H.tateUntwist redH.smooth)).space m =
      Untwist.sub ((CohomologyHeight.T redH).space m) :=
  height_layers redH d H.tateAction
    (H.tate_factors redH.smooth) m

theorem layers_H (m : ℤ) :
    (d.heightFiltration (H.cupUntwist redH.smooth)).space m =
      Untwist.sub ((CohomologyHeight.BarH redH).space m) :=
  height_layers redH d H.cupAction
    (H.cup_factors redH.smooth) m

end
end PhaseTwo.HeightImage
