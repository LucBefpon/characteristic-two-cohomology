import CharTwo.BarNerveCup

/-! Bilinearity and functoriality of the convolution of list functions. -/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}

variable {X Y : Type}

theorem cup_add_right (F H J : List X → R) (l : List X) :
    cup (H+J) l F = cup H l F + cup J l F := by
  induction l generalizing F with
  | nil => rw [cup_nil, cup_nil, cup_nil, Pi.add_apply, mul_add]
  | cons x l ih =>
    rw [cup_cons, cup_cons, cup_cons, Pi.add_apply, mul_add, ih, add_add_add_comm]

theorem cup_smul_right (F H : List X → R) (s : R) (l : List X) :
    cup (s • H) l F = s • cup H l F := by
  induction l generalizing F with
  | nil => rw [cup_nil, cup_nil, Pi.smul_apply, mul_smul_comm]
  | cons x l ih =>
    rw [cup_cons, cup_cons, Pi.smul_apply, mul_smul_comm, ih, smul_add]

theorem cup_map (τ : X → Y) (F H : List Y → R) (l : List X) :
    cup H (l.map τ) F = cup (H ∘ List.map τ) l (F ∘ List.map τ) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, cup_cons, cup_cons, ih]
    rfl


end
end CharTwo.Bar.Nerve
