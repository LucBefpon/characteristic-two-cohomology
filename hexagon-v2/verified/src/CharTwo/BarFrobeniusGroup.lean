import CharTwo.BarFrobeniusTwist

/-!
# Kernel and image of relative Frobenius

The kernel equality is over every test algebra and does not require
smoothness. Smoothness gives injectivity on the twisted coordinate ring.
-/
namespace CharTwo
open scoped TensorProduct
open Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

namespace Relative
variable (K A : Type) [Field K] [CharP K 2] [CommRing A] [Algebra K A]

def tensor : A ⊗[K] A →+* Twist K A ⊗[K] Twist K A :=
  (Scalar.tensor K (Scalars K) A A).toRingHom

theorem tensor_gen (a b : A) :
    tensor K A (a ⊗ₜ[K] b) = (gen K A a ⊗ₜ[K] gen K A b) :=
  Scalar.tensor_tmul (Scalars K) a b

theorem pull_range : (pull K A).range = squares K A := by
  refine le_antisymm ?_ (Algebra.adjoin_le ?_)
  · intro y hy
    obtain ⟨x,rfl⟩ := (AlgHom.mem_range _).mp hy
    clear hy
    induction x using induction K A with
    | hg a => rw [pull_gen]; exact sq_mem K _
    | ha x y hx hy => rw [map_add]; exact (squares K A).add_mem hx hy
    | hs c x hx => rw [map_smul]; exact (squares K A).smul_mem hx c
  · rintro _ ⟨a,rfl⟩
    exact ⟨gen K A a,pull_gen K A a⟩

end Relative

namespace AffineGroup
open Relative
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A] (G : AffineGroup K A)

theorem frobeniusTwist_comul (a : A) :
    G.frobeniusTwist.Δ (gen K A a) = Relative.tensor K A (G.Δ a) :=
  G.extendField_Δ (Scalars K) a

/-- The relative Frobenius of the given group, over the original field. -/
def relativeFrobenius : G.Hom G.frobeniusTwist where
  pull := Relative.pull K A
  product := by
    intro R _ _ x y
    apply Point.ext
    apply Relative.ext K A
    intro a
    change (x*y).eval (Relative.pull K A (gen K A a)) =
      productMap (x.eval.comp (Relative.pull K A)) (y.eval.comp (Relative.pull K A))
        (G.frobeniusTwist.Δ (gen K A a))
    rw [pull_gen,map_pow,Point.mul_eval,G.frobeniusTwist_comul]
    generalize G.Δ a = t
    induction t using TensorProduct.inductionOn with
    | add s t hs ht => rw [map_add,add_sq K,hs,ht,map_add,map_add]
    | tmul a b =>
      rw [tensor_gen,productMap_apply_tmul,productMap_apply_tmul,AlgHom.comp_apply,
        AlgHom.comp_apply,pull_gen,pull_gen,map_pow,map_pow,mul_pow]

theorem relativeFrobenius_gen (a : A) :
    G.relativeFrobenius.pull (gen K A a) = a ^ 2 := pull_gen K A a

theorem relativeFrobenius_range : G.relativeFrobenius.pull.range = squares K A := pull_range K A

theorem relativeFrobenius_injective [Algebra.FiniteType K A] (s : G.Smooth) :
    Function.Injective G.relativeFrobenius.pull := by
  let : IsReduced (Twist K A) := s.reduced_tensor (Scalars K)
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  apply eq_zero_of_pow_eq_zero (n := 2)
  change Relative.pull K A x = 0 at hx
  rw [← gen_square,hx]
  exact TensorProduct.tmul_zero _ _

theorem relativeFrobenius_first {R : Type} [CommRing R] [Algebra K R] (g : G.Point R) :
    G.relativeFrobenius.point g = 1 ↔ G.InFirst g := by
  rw [← map_one G.relativeFrobenius.point]
  constructor
  · intro h a
    have he := congrArg (fun x : G.frobeniusTwist.Point R => x.eval (gen K A a)) h
    simp only [Hom.point_eval,G.relativeFrobenius_gen,map_pow,Point.one_eval] at he
    exact he
  · intro h
    apply Point.ext
    apply Relative.ext K A
    intro a
    rw [Hom.point_eval,Hom.point_eval,G.relativeFrobenius_gen,map_pow,map_pow,Point.one_eval,h]

theorem relativeFrobenius_kernel (R : Type) [CommRing R] [Algebra K R] :
    (G.relativeFrobenius.point (R := R)).ker = G.firstSubgroup R :=
  Subgroup.ext fun g => G.relativeFrobenius_first g

end AffineGroup
end
end CharTwo
