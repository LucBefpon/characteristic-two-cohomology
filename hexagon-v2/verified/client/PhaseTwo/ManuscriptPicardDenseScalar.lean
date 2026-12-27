import PhaseTwo.ManuscriptPicardFlagRegular
import CharTwo.ScalarGeometry

/-! # Density of the regular class on the scalar extension -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
open CharTwo CharTwo.AffineGroup Algebra.TensorProduct

variable {K L E A B C R T : Type} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L] [Algebra E L] [IsScalarTower K E L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
    {G : AffineGroup K A} {H : AffineGroup K B} {N : AffineGroup K C}
    {π : H.Hom G} {j : N.Hom H} {p : ℕ}

theorem DenseClass.scalar (hd : DenseClass p G L) : DenseClass p (G.extendField L) L := by
  let e := G.restrictPoint L L
  obtain ⟨x,hx,hd⟩ := hd
  refine ⟨e.symm x,?_,?_⟩
  · obtain ⟨n,hn⟩ := hx
    exact ⟨n,by rw [← map_pow,hn,map_one]⟩
  intro Z hZ hg y hy
  have h : e.symm (e y) ∈ Z := by
    refine hd _ (hZ.restrictPoint_symm L) ?_ (e y) ?_
    · intro g
      change e.symm _ ∈ Z
      rw [map_mul,map_mul,map_inv]
      exact hg _
    obtain ⟨n,hn⟩ := hy
    exact ⟨n,by rw [← map_pow,hn,map_one]⟩
  rwa [e.symm_apply_apply] at h

theorem SplitRegular.dense [Fact p.Prime] [CharP K p] [Algebra.FiniteType K A] [IsAlgClosed L]
    (d : SplitRegular p G E L) (hs : SmoothConnected G) : DenseClass p (G.extendField L) L :=
  (d.data hs).2.scalar

end PhaseTwo.ManuscriptPicard.Unipotent
