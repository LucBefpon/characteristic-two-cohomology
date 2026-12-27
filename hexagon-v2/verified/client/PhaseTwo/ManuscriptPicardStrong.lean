import PhaseTwo.ManuscriptPicardComparison

/-!
# Ascending from a character to an invertible ideal

A finite expression of one as a sum of products of opposite weights
makes each weight space an invertible module. Multiplication by a
chosen nonzero opposite weight embeds that module into the base ring.
-/

noncomputable section
namespace PhaseTwo.ManuscriptPicard

open scoped Classical nonZeroDivisors

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {R A M L : Type} [CommRing R] [CommRing A] [CommGroup M]
    [Field L] [Algebra R L] [IsFractionRing R L] {f : R →+* A}
    {I J U V : Submodule R L} {c d : M}

namespace Grading

variable (E : Grading f M)

def Strong (c : M) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p q : ι → A),
    (∀ i, E.eig c (p i)) ∧ (∀ i, E.eig c⁻¹ (q i)) ∧ ∑ i, p i*q i = 1

def slice (c : M) (b : A) (t : L) : Submodule R L where
  carrier := {x | ∃ a, E.eig c a ∧ relates f (x*t) (a*b)}
  zero_mem' := ⟨0,E.zero _,0,by rw [map_zero,zero_mul],by rw [map_zero,zero_mul]⟩
  add_mem' := by
    rintro x y ⟨a,ha,he⟩ ⟨a',ha',he'⟩
    exact ⟨_,E.add ha ha',by rw [add_mul,add_mul]; exact he.add he'⟩
  smul_mem' := by
    rintro r x ⟨a,ha,he⟩
    have h := E.mul ((E.image _).mpr ⟨r,rfl⟩) ha
    rw [one_mul] at h
    refine ⟨_,h,?_⟩
    rw [Algebra.smul_def,mul_assoc,mul_assoc (f r)]
    exact (show relates f (algebraMap R L r) (f r) from ⟨_,rfl,rfl⟩).mul he

variable {E} {p q a b : A} {s : R} {x y : L}

theorem base_product (ha : E.eig c a) (hb : E.eig c⁻¹ b) : ∃ r, f r = a*b :=
  (E.image _).mp (by simpa only [mul_inv_cancel] using E.mul ha hb)

theorem slice_pair (hs : f s = p*q) (hn : s ≠ 0)
    (ha : E.eig c a) (hb : E.eig c⁻¹ b) (he : relates f (x*(1:L)) (a*q))
    (he' : relates f (y*algebraMap R L s) (b*p)) : relates f (x*y) (a*b) := by
  rw [mul_one] at he
  obtain ⟨r,hr⟩ := base_product ha hb
  obtain ⟨k,hk,hk'⟩ := he.mul he'
  have h : k = r*s := by
    apply E.injective
    rw [hk',map_mul,hr,hs]
    ring
  refine ⟨r,?_,hr⟩
  have hs' : algebraMap R L s ≠ 0 := fun h =>
    hn (IsFractionRing.injective R L (h.trans (map_zero _).symm))
  rw [h,map_mul,← mul_assoc x] at hk
  exact mul_right_cancel₀ hs' hk

theorem slice_mem (hs : f s = p*q) (hp : E.eig c p) (hq : E.eig c⁻¹ q)
    (ha : E.eig c a) (hb : E.eig c⁻¹ b) {r : R} (hr : f r = a*b)
    (hn : s ≠ 0) :
    algebraMap R L r ∈ E.slice c q (1 : L) * E.slice c⁻¹ p (algebraMap R L s) := by
  obtain ⟨u,hu⟩ := base_product ha hq
  obtain ⟨v,hv⟩ := base_product hp hb
  have hs' : algebraMap R L s ≠ 0 := fun h =>
    hn (IsFractionRing.injective R L (h.trans (map_zero _).symm))
  let x := algebraMap R L u
  let y := algebraMap R L v / algebraMap R L s
  have hx : x ∈ E.slice c q (1 : L) := ⟨a,ha,u,(mul_one x).symm,hu⟩
  have hy : y ∈ E.slice c⁻¹ p (algebraMap R L s) :=
    ⟨b,hb,v,(div_mul_cancel₀ _ hs').symm,hv.trans (mul_comm _ _)⟩
  have h : u*v = r*s := by
    apply E.injective
    rw [map_mul,map_mul,hu,hv,hr,hs]
    ring
  have he : x*y = algebraMap R L r := by
    dsimp only [x,y]
    rw [← mul_div_assoc,← map_mul,h,map_mul,mul_div_cancel_right₀ _ hs']
  rw [← he]
  exact Submodule.mul_mem_mul hx hy

variable (L)

theorem Strong.realize [Nontrivial A] (h : E.Strong c) :
    ∃ I J : Submodule R L, I*J = 1 ∧ E.Realizes I J c := by
  obtain ⟨ι,fi,p,q,hp,hq,he⟩ := h
  choose u hu using fun i => base_product (hp i) (hq i)
  have hs : ∑ i, u i = 1 := E.injective (by rw [map_sum,map_one]; simp_rw [hu]; exact he)
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! hz
    have hh := (congrArg f hs).trans (map_one _)
    simp only [hz,Finset.sum_const_zero,map_zero] at hh
    exact zero_ne_one hh
  let I := E.slice c (q i) (1 : L)
  let J := E.slice c⁻¹ (p i) (algebraMap R L (u i))
  have hh (x : I) : ∃ a, E.eig c a ∧ relates f (x.val*1) (a*q i) := x.property
  have hh' (y : J) : ∃ b, E.eig c⁻¹ b ∧
      relates f (y.val*algebraMap R L (u i)) (b*p i) := y.property
  choose a ha ha' using hh
  choose b hb hb' using hh'
  have hxy (x : I) (y : J) := slice_pair (hu i) hi (ha x) (hb y) (ha' x) (hb' y)
  refine ⟨I,J,le_antisymm ?_ ?_,a,b,ha,hb,hxy⟩
  · intro z hz
    refine Submodule.mul_induction_on hz ?_ (fun x y => Submodule.add_mem _)
    intro x hx y hy
    obtain ⟨r,hr,_⟩ := hxy ⟨x,hx⟩ ⟨y,hy⟩
    exact Submodule.mem_one.mpr ⟨_,hr⟩
  apply Submodule.one_le.mpr
  rw [← map_one (algebraMap R L),← hs,map_sum]
  exact Submodule.sum_mem _ (fun j _ => slice_mem (hu i) (hp i) (hq i) (hp j) (hq j) (hu j) hi)

end Grading
end PhaseTwo.ManuscriptPicard
