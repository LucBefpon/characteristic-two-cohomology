import PhaseTwo.CartanChart
import PhaseTwo.GaloisBlockDirect
import PhaseTwo.GaloisProjectionEquivariant

/-! # Galois blocks carry the section product, the two degrees and the original action -/
namespace PhaseTwo.WeightBlock
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice GroundSection
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} [CommRing R] [Algebra K R]
variable {E L : Type} [Field E] [Algebra K E] [CharP E 2]
    [Field L] [Algebra E L] [CharP L 2] [IsAlgClosed L]
    {F : ((G.extendField E).extendField L).Flag} {d : F.Data}
    {X : G.AlgebraAction R} {J : ℤ → Submodule K R} {P : ℕ → Submodule K R}
namespace Chart
variable (u : Chart X J P d)
variable [Algebra.FiniteType K A] (red : G.Reductive)
    {σ : (splitTorus E F.rank).Hom (G.extendField E).frobeniusTwist} (hs : UpperField.Matches F σ)

theorem multiplicative : (u.system red hs).Multiplicative :=
  ⟨product u.iso,product_nonzero u.iso (red.extendField E) hs⟩

theorem gradeHeight : (u.system red hs).Grade J (fun i => d.height i.val) where
  layer := layer u.iso
  away i m x hx h := (row_iff u.iso m x).mp hx i h

theorem gradeDegree : (u.system red hs).Grade P d.charDegree where
  layer := column u.iso (red.extendField E)
  away i q x hx h := (degree_iff u.iso q x).mp hx i
    (fun he => h ((d.charDegree_iff ((red.extendField E).extendField L) i q).mpr he))

variable [FiniteDimensional K E] [IsGalois K E]

theorem rational_projection (a : (u.system red hs).Index) :
    X.rep.Intertwines X.rep ((u.system red hs).projection a) := by
  apply GaloisProjection.reflect_equivariant (E := E) X
  rw [GaloisBlock.System.projection_base,Bar.FiniteGroup.intertwines_all]
  intro v x
  rw [LinearMap.sum_apply,map_sum,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun i _ =>
    (Bar.FiniteGroup.intertwines_all _ _ _).mp (u.equivariant red i) v x

theorem stable_piece (a : (u.system red hs).Index) :
    X.rep.CoeffStable ((u.system red hs).piece a) := by
  rintro v _ ⟨x,rfl⟩
  exact ⟨_,((Bar.FiniteGroup.intertwines_all _ _ _).mp (u.rational_projection red hs a) v x).symm⟩

end Chart
end
end PhaseTwo.WeightBlock
