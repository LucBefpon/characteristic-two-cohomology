import PhaseTwo.CartanGrade
import PhaseTwo.CartanProjectSize
import PhaseTwo.GaloisBlockCardinality
import PhaseTwo.GaloisBlockGrade

/-!
# Splitting and dimensions of an individual rational summand

The same section coordinates compare every summand with its finite
family of induced modules. The dimension is computed over the original
field with the full orbit size, including even orbits.
-/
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
variable [FiniteDimensional K E] [IsGalois K E]

theorem piece_finite (a : (u.system red hs).Index) :
    Module.Finite K ((u.system red hs).piece a) :=
  (u.system red hs).piece_finite a fun i _ => finite u.iso (red.extendField E) i

theorem piece_dimension (a : (u.system red hs).Index) :
    Module.finrank K ((u.system red hs).piece a) =
      ∑ i ∈ a.val, Module.finrank L (d.nabla i.val) := by
  rw [(u.system red hs).piece_finrank a fun i _ => finite u.iso (red.extendField E) i]
  exact Finset.sum_congr rfl fun i _ => size u.iso (red.extendField E) hs i

theorem piece_size (a : (u.system red hs).Index) (i : d.Λ) (hi : i ∈ a.val) :
    Module.finrank K ((u.system red hs).piece a) =
      a.val.card * Module.finrank L (d.nabla i.val) := by
  rw [(u.system red hs).piece_finrank_eq hi (finite u.iso (red.extendField E) i)]
  exact congrArg (a.val.card * ·) (size u.iso (red.extendField E) hs i)

def sections (a : (u.system red hs).Index) :
    E ⊗[K] (u.system red hs).piece a ≃ₗ[E] ((j : a.val) → induced d j.val.val) :=
  ((u.system red hs).pieceEquiv a).trans (LinearEquiv.piCongrRight
    fun j : a.val => rangeEquiv u.iso j.val)

theorem sections_tmul (a : (u.system red hs).Index) (c : E)
    (x : (u.system red hs).piece a) (j : a.val) :
    (u.sections red hs a (c ⊗ₜ[K] x) j).val =
      read d j.val (u.iso.equiv (c ⊗ₜ[K] x.val)) :=
  at_index u.iso j.val (c ⊗ₜ[K] x.val)

theorem sections_apply (a : (u.system red hs).Index)
    (x : E ⊗[K] (u.system red hs).piece a) (j : a.val) :
    (u.sections red hs a x j).val = read d j.val
      (u.iso.equiv (((u.system red hs).piece a).subtype.baseChange E x)) := by
  induction x using TensorProduct.inductionOn with
  | tmul c x => exact u.sections_tmul red hs a c x j
  | add x y hx hy =>
    rw [map_add,Pi.add_apply,Submodule.coe_add,hx,hy,map_add,map_add,map_add]

omit [FiniteDimensional K E] [IsGalois K E] [Algebra.FiniteType K A] in
theorem section_rational (i : d.Λ) :
    u.twist.rep.Intertwines (G.extendField E).frobeniusTwist.leftRegular.rep
      ((read d i).comp u.iso.equiv.toLinearMap) := by
  apply (Bar.FiniteGroup.intertwines_all _ _ _).mpr
  exact fun v x => (read_action u.iso i v x).symm

end Chart
end
end PhaseTwo.WeightBlock
