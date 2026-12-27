import CharTwo.Evaluation
import CharTwo.Reductive
import Mathlib.Order.Zorn

/-!
# Extending a partially lifted field map in characteristic two

Above a square-zero thickening every square has a prescribed lift.
A partial lift containing these squares extends over any missing
element by adjoining one chosen lift. The quadratic relation for
that element holds automatically.
-/
namespace CharTwo.Symbol.FieldLift
noncomputable section
set_option autoImplicit false

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
  [CommRing S] [Algebra K S] {p : R →ₐ[K] S} {f : L →ₐ[K] S}
  {D : Subalgebra K (L × R)}

structure Graph (p : R →ₐ[K] S) (f : L →ₐ[K] S) (D : Subalgebra K (L × R)) : Prop where
  square : ∀ x : L, ∀ y : R, p y = f x → (x^2,y^2) ∈ D
  reduces : ∀ z ∈ D, p z.2 = f z.1
  separates : ∀ z ∈ D, z.1 = 0 → z.2 = 0

theorem add_sq (K : Type) [Field K] [CharP K 2] [Algebra K R] (x y : R) :
    (x+y)^2 = x^2+y^2 := by
  rw [sq,sq,sq,add_mul,mul_add,mul_add,mul_comm y x,add_assoc,← add_assoc (x*y),
    twice K,zero_add]

theorem initial [CharP K 2] (perfect : ∀ c : K, ∃ b, b^2 = c)
    (hz : ∀ x y : R, p x = 0 → p y = 0 → x*y = 0) (f : L →ₐ[K] S) :
    ∃ D : Subalgebra K (L × R), Graph p f D := by
  let D : Subalgebra K (L × R) := {
    carrier := {z | ∃ x : L, ∃ y : R, p y = f x ∧ (x^2,y^2) = z}
    zero_mem' := ⟨0,0,by rw [map_zero,map_zero],by simp⟩
    one_mem' := ⟨1,1,by rw [map_one,map_one],by simp⟩
    add_mem' := by
      rintro _ _ ⟨x,y,h,rfl⟩ ⟨x',y',h',rfl⟩
      exact ⟨x+x',y+y',by rw [map_add,h,h',map_add],by rw [add_sq K,add_sq K]; rfl⟩
    mul_mem' := by
      rintro _ _ ⟨x,y,h,rfl⟩ ⟨x',y',h',rfl⟩
      exact ⟨x*x',y*y',by rw [map_mul,h,h',map_mul],by rw [mul_pow,mul_pow]; rfl⟩
    algebraMap_mem' := by
      intro c
      obtain ⟨b,rfl⟩ := perfect c
      exact ⟨algebraMap K L b,algebraMap K R b,by rw [AlgHom.commutes,AlgHom.commutes],
        by rw [← map_pow,← map_pow];rfl⟩ }
  refine ⟨D,fun x y h => ⟨x,y,h,rfl⟩,?_,?_⟩
  · rintro _ ⟨x,y,h,rfl⟩
    change p (y^2) = f (x^2)
    rw [map_pow,h,map_pow]
  · rintro _ ⟨x,y,h,rfl⟩ h0
    have hx : x = 0 := eq_zero_of_pow_eq_zero (show x^2 = 0 from h0)
    rw [hx,map_zero] at h
    exact (sq y).trans (hz _ _ h h)

variable {w : L × R}

def join (D : Subalgebra K (L × R)) (w : L × R) (hw : w^2 ∈ D) :
    Subalgebra K (L × R) where
  carrier := {z | ∃ a ∈ D, ∃ b ∈ D, a+b*w = z}
  zero_mem' := ⟨0,D.zero_mem,0,D.zero_mem,by simp⟩
  one_mem' := ⟨1,D.one_mem,0,D.zero_mem,by simp⟩
  algebraMap_mem' c := ⟨_,D.algebraMap_mem c,0,D.zero_mem,by simp⟩
  add_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,e,he,rfl⟩
    exact ⟨_,D.add_mem ha hc,_,D.add_mem hb he,by rw [add_mul,add_add_add_comm]⟩
  mul_mem' := by
    rintro _ _ ⟨a,ha,b,hb,rfl⟩ ⟨c,hc,e,he,rfl⟩
    exact ⟨_,D.add_mem (D.mul_mem ha hc) (D.mul_mem (D.mul_mem hb he) hw),
      _,D.add_mem (D.mul_mem ha he) (D.mul_mem hb hc),by ring⟩

theorem join_le (hw : w^2 ∈ D) : D ≤ join D w hw :=
  fun _ hx => ⟨_,hx,0,D.zero_mem,by simp⟩

theorem mem_join (hw : w^2 ∈ D) : w ∈ join D w hw :=
  ⟨0,D.zero_mem,1,D.one_mem,by simp⟩

namespace Graph
variable (h : Graph p f D) (hp : Function.Surjective p)
include h hp

theorem inverse (b : L × R) (hb : b ∈ D) :
    ∃ c ∈ D, c.1 = b.1⁻¹ := by
  obtain ⟨y,hy⟩ := hp (f b.1⁻¹)
  refine ⟨_,D.mul_mem hb (h.square b.1⁻¹ y hy),?_⟩
  change b.1 * b.1⁻¹^2 = b.1⁻¹
  by_cases hn : b.1 = 0
  · rw [hn,zero_mul,inv_zero]
  · rw [sq,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem adjoin (hw : w^2 ∈ D) (he : p w.2 = f w.1) (hn : ∀ z ∈ D, z.1 ≠ w.1) :
    Graph p f (join D w hw) := by
  refine ⟨fun x y hxy => join_le hw (h.square x y hxy),?_,?_⟩
  · rintro _ ⟨a,ha,b,hb,rfl⟩
    simp only [Prod.snd_add,Prod.fst_add,Prod.snd_mul,Prod.fst_mul,map_add,map_mul,
      h.reduces a ha,h.reduces b hb,he]
  · rintro _ ⟨a,ha,b,hb,rfl⟩ hh
    change a.1 + b.1*w.1 = 0 at hh
    change a.2 + b.2*w.2 = 0
    by_cases h0 : b.1 = 0
    · rw [h0,zero_mul,add_zero] at hh
      rw [h.separates _ ha hh,h.separates _ hb h0,zero_mul,zero_add]
    obtain ⟨c,hc,he'⟩ := h.inverse hp b hb
    exfalso
    apply hn _ (D.mul_mem hc (D.neg_mem ha))
    change c.1 * -a.1 = w.1
    rw [he',neg_eq_of_add_eq_zero_right hh,inv_mul_cancel_left₀ h0]

end Graph
end
end CharTwo.Symbol.FieldLift
