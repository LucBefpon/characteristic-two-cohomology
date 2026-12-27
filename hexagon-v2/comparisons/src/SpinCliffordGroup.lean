import SpinCliffordAction

/-!
# Spin as the even norm-one normalizer in the Clifford algebra

The definition only mentions the universal Clifford algebra, its canonical
vectors, its even part and reversion. No group of isometries enters it.
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
variable {n : ℕ} {alt : Bool} {R S : Type} [CommRing R] [CommRing S]

def Stable (z : algebra n alt R) : Prop :=
  ∀ x : Space n alt R, ∃ y : Space n alt R, z * ι x * reversal z = ι y

structure IsSpin (z : algebra n alt R) : Prop where
  degree : z ∈ even n alt R
  left : reversal z * z = 1
  right : z * reversal z = 1
  forward : Stable z
  backward : Stable (reversal z)

abbrev Spin (n : ℕ) (alt : Bool) (R : Type) [CommRing R] :=
  {z : algebra n alt R // IsSpin z}

variable {z w : algebra n alt R}

theorem reverse_even (h : z ∈ even n alt R) : reversal z ∈ even n alt R := by
  unfold even at h
  induction h using Algebra.adjoin_induction with
  | mem _ h =>
    obtain ⟨⟨x,y⟩,rfl⟩ := h
    rw [reversal_mul,reversal_ι,reversal_ι]
    exact Algebra.subset_adjoin (Set.mem_range_self (y,x))
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one,map_smul,reversal_one]
    exact (even n alt R).smul_mem (even n alt R).one_mem r
  | add _ _ _ _ ha hb => rw [map_add]; exact (even n alt R).add_mem ha hb
  | mul _ _ _ _ ha hb => rw [reversal_mul]; exact (even n alt R).mul_mem hb ha

theorem Stable.mul (h : Stable z) (k : Stable w) : Stable (z*w) := by
  intro x
  obtain ⟨y,hy⟩ := k x
  obtain ⟨v,hv⟩ := h y
  refine ⟨v,?_⟩
  rw [reversal_mul,mul_assoc z w,← mul_assoc _ (reversal w),mul_assoc z (w * ι x),hy,hv]

theorem IsSpin.mul (h : IsSpin z) (k : IsSpin w) : IsSpin (z*w) := by
  refine ⟨(even n alt R).mul_mem h.degree k.degree,?_,?_,h.forward.mul k.forward,?_⟩
  · rw [reversal_mul,mul_assoc,← mul_assoc (reversal z),h.left,one_mul,k.left]
  · rw [reversal_mul,mul_assoc,← mul_assoc w,k.right,one_mul,h.right]
  rw [reversal_mul]
  exact k.backward.mul h.backward

theorem IsSpin.inv (h : IsSpin z) : IsSpin (reversal z) := by
  refine ⟨reverse_even h.degree,?_,?_,h.backward,?_⟩
  · rw [reversal_reversal,h.right]
  · rw [reversal_reversal,h.left]
  rw [reversal_reversal]
  exact h.forward

instance : Group (Spin n alt R) where
  one := ⟨1,by
    have he : Stable (1 : algebra n alt R) := fun x => ⟨x,by rw [reversal_one,one_mul,mul_one]⟩
    exact ⟨(even n alt R).one_mem,by rw [reversal_one,one_mul],by rw [reversal_one,one_mul],
      he,by rw [reversal_one]; exact he⟩⟩
  mul x y := ⟨x.val * y.val,x.property.mul y.property⟩
  inv x := ⟨reversal x.val,x.property.inv⟩
  mul_assoc x y u := Subtype.ext (mul_assoc x.val y.val u.val)
  one_mul x := Subtype.ext (one_mul x.val)
  mul_one x := Subtype.ext (mul_one x.val)
  inv_mul_cancel x := Subtype.ext x.property.left

/-- A faithful coordinate on even units, read directly in the full algebra. -/
def coord : Spin n alt R →* Mat n R where
  toFun z := z.val.val false false
  map_one' := Matrix.one_apply_eq _
  map_mul' z w := by
    obtain ⟨P,_,hp⟩ := even_diag z.property.degree
    obtain ⟨Q,_,hq⟩ := even_diag w.property.degree
    change (z.val.val * w.val.val) false false = z.val.val false false * w.val.val false false
    rw [hp,hq,← map_mul]
    rfl

theorem coord_diag (z : Spin n alt R) : z.val.val = diag (coord z) := by
  obtain ⟨P,_,hp⟩ := even_diag z.property.degree
  change z.val.val = diag (z.val.val false false)
  rw [hp]
  rfl

theorem coord_mem (z : Spin n alt R) : coord z ∈ pairs n alt R := by
  obtain ⟨P,h,hp⟩ := even_diag z.property.degree
  rw [coord_diag] at hp
  rwa [diag_injective hp]

theorem coord_injective : Function.Injective (coord (n := n) (alt := alt) (R := R)) := by
  intro x y he
  exact Subtype.ext (Subtype.ext ((coord_diag x).trans
    ((congrArg diag he).trans (coord_diag y).symm)))

theorem coord_inverse (z : Spin n alt R) : coord z⁻¹ = rev (coord z) := by
  apply diag_injective
  rw [← coord_diag]
  change bar z.val.val = _
  rw [coord_diag,bar_diag]

theorem coord_left (z : Spin n alt R) : rev (coord z) * coord z = 1 := by
  rw [← coord_inverse,← map_mul,inv_mul_cancel,map_one]

theorem coord_right (z : Spin n alt R) : coord z * rev (coord z) = 1 := by
  rw [← coord_inverse,← map_mul,mul_inv_cancel,map_one]

theorem acts_iff {P : Mat n R} (he : z.val = diag P) (x y : Space n alt R) :
    z * ι x * reversal z = ι y ↔ P * phi x * rev P = phi y := by
  rw [← Subtype.val_injective.eq_iff]
  change z.val * off (phi x) * bar z.val = off (phi y) ↔ _
  rw [he,bar_diag,diag_off,off_diag,off_injective.eq_iff]

theorem vector_exists [CharP R 2] (z : Spin n alt R) :
    ∃! g : End n alt R, Realizes (coord z) g := by
  have hb (i : Index n alt) :
      ∃ y : Space n alt R, coord z * phi (Pi.single i 1 : Space n alt R) * rev (coord z) = phi y := by
    obtain ⟨y,hy⟩ := z.property.forward (Pi.single i 1)
    exact ⟨y,(acts_iff (coord_diag z) _ _).mp hy⟩
  choose f hf using hb
  let g : End n alt R := Matrix.of fun i j => f j i
  have hr : Realizes (coord z) g := by
    refine ⟨coord_left z,coord_right z,acts_basis ?_⟩
    intro i
    have h := congrArg (· * coord z) (hf i)
    rw [mul_assoc _ (rev _),coord_left,mul_one] at h
    exact h
  exact ⟨g,hr,fun _ hk => hk.unique_action hr⟩

theorem coord_range [CharP R 2] (P : Mat n R) :
    (∃ z : Spin n alt R, coord z = P) ↔
    P ∈ pairs n alt R ∧ ∃ g : End n alt R, Realizes P g := by
  constructor
  · rintro ⟨z,rfl⟩
    exact ⟨coord_mem z,(vector_exists z).exists⟩
  rintro ⟨hp,g,hg⟩
  obtain ⟨z,hz,he⟩ := diag_even hp
  have hs : IsSpin z := by
    refine ⟨hz,Subtype.ext ?_,Subtype.ext ?_,fun x => ⟨_,(acts_iff he _ _).mpr (hg.conjugate x)⟩,?_⟩
    · change bar z.val * z.val = 1
      rw [he,bar_diag,← map_mul,hg.left,map_one]
    · change z.val * bar z.val = 1
      rw [he,bar_diag,← map_mul,hg.right,map_one]
    intro x
    have hk : (reversal z).val = diag (rev P) := by rw [reversal_val,he,bar_diag]
    exact ⟨_,(acts_iff hk _ _).mpr ((hg.inverse hg.orthogonal).conjugate x)⟩
  exact ⟨⟨z,hs⟩,congrArg (fun a : Blocks n R => a false false) he⟩

#print axioms coord_range
#print axioms vector_exists

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
