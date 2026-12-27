import PhaseTwo.ManuscriptStabilizer
import PhaseTwo.RepDTorus

/-!
# Averaging a finite set of translation characters

The preimage of a scheme centralizer need not be reduced. Its characters
are tested on the coordinate ring. A slice of comultiplication kills
one unwanted group-like vector and preserves the unit. Iteration gives
the projection onto the trivial character. The sum of distinct characters
is dual to this projection under multiplication.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Translation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}

def MultiplicativePoint (D : AffineGroup K B) (z : Y.Point B) : Prop :=
  ∀ (R : Type) [CommRing R] [Algebra K R] (u v : D.Point R),
    Point.extend (u*v).eval z = Point.extend u.eval z * Point.extend v.eval z

structure Weights (D : AffineGroup K B) (z : Y.Point B) where
  chars : Finset B
  one : (1 : B) ∈ chars
  group : ∀ b ∈ chars, D.GroupLike b
  image : ∀ b ∈ chars, b ∈ z.eval.range
  square : ∀ b ∈ chars, b*b = 1
  mul : ∀ b ∈ chars, ∀ c ∈ chars, b*c ∈ chars
  span : ∀ a : A, z.eval a ∈ Submodule.span K (chars : Set B)

structure Average (D : AffineGroup K B) (z : Y.Point B) where
  μ : B →ₗ[K] K
  one : μ 1 = 1
  shift : ∀ (R : Type) [CommRing R] [Algebra K R] (u : D.Point R) (a : A),
    slice μ ((Point.extend (includeLeft : B →ₐ[K] B ⊗[K] R) D.generic *
      Point.extend includeRight u).eval (z.eval a)) = algebraMap K R (μ (z.eval a))
  norm : A
  norm_eval : ∀ a : A, μ (z.eval norm * z.eval a) = D.ε (z.eval a)
  square : ∀ a : A, (z.eval a)^2 = algebraMap K B ((D.ε (z.eval a))^2)

theorem killing (D : AffineGroup K B) (s : Finset B)
    (h : ∀ b ∈ s, D.GroupLike b) :
    ∃ μ : B →ₗ[K] K, μ 1 = 1 ∧ ∀ b ∈ s, b ≠ 1 → μ b = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨D.ε.toLinearMap,map_one D.ε,by simp⟩
  | @insert c s hc ih =>
    obtain ⟨μ,hμ,hm⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    by_cases hc' : c = 1
    · subst c
      refine ⟨μ,hμ,fun b hb hn => ?_⟩
      exact hm b ((Finset.mem_insert.mp hb).resolve_left hn) hn
    obtain ⟨p,hp⟩ := Module.Projective.exists_dual_eq_one K (sub_ne_zero.mpr (Ne.symm hc'))
    let q := p - p c • D.ε.toLinearMap
    have hq (b : B) (hb : D.GroupLike b) : q b = p b - p c := by
      change p b - p c • D.ε b = _
      rw [hb.one,smul_eq_mul,mul_one]
    let r := μ.comp ((slice q).comp D.Δ.toLinearMap)
    have hr (b : B) (hb : D.GroupLike b) : r b = (p b - p c) * μ b := by
      change μ (slice q (D.Δ b)) = _
      rw [hb.mul,slice_tmul,hq b hb,map_smul,smul_eq_mul]
    refine ⟨r,?_,?_⟩
    · have h1 : D.GroupLike 1 := ⟨map_one _,map_one _⟩
      rw [hr 1 h1,← map_sub,hp,hμ,mul_one]
    intro b hb hn
    rw [hr b (h b hb)]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [sub_self,zero_mul]
    rw [hm b hb hn,mul_zero]

theorem Weights.average [CharP K 2] (w : Weights D z) : Nonempty (Average D z) := by
  obtain ⟨μ,hμ,hkill⟩ := killing D w.chars w.group
  have hδ : ∑ i ∈ w.chars, i ∈ z.eval.range := z.eval.range.sum_mem (fun b hb => w.image b hb)
  obtain ⟨a,ha⟩ := hδ
  change z.eval a = ∑ i ∈ w.chars, i at ha
  refine ⟨⟨μ,hμ,?_,a,?_,?_⟩⟩
  · intro R _ _ u x
    let v := Point.extend (includeLeft : B →ₐ[K] B ⊗[K] R) D.generic *
      Point.extend includeRight u
    change slice μ (v.eval (z.eval x)) = _
    have hm := w.span x
    generalize z.eval x = c at hm ⊢
    induction hm using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
    | smul t b _ hb =>
      rw [map_smul,map_smul,hb,map_smul,smul_eq_mul,map_mul,Algebra.smul_def]
    | mem b hb =>
      rw [show v = _ from rfl,(w.group b hb).eval_mul]
      change slice μ ((b ⊗ₜ[K] (1 : R))*((1 : B) ⊗ₜ[K] u.eval b)) = _
      rw [tmul_mul_tmul,mul_one,one_mul,slice_tmul]
      by_cases he : b = 1
      · rw [he,hμ,map_one,one_smul,map_one]
      rw [hkill b hb he,zero_smul,map_zero]
  · intro x
    have hm := w.span x
    generalize z.eval x = c at hm ⊢
    induction hm using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add,map_add,hx,hy,map_add]
    | smul t b _ hb => rw [mul_smul_comm,map_smul,hb,map_smul]
    | mem b hb =>
      rw [ha,Finset.sum_mul,map_sum,(w.group b hb).one,Finset.sum_eq_single_of_mem b hb]
      · rw [w.square b hb,hμ]
      intro i hi hn
      apply hkill _ (w.mul i hi b hb)
      intro h
      apply hn
      calc i = i*(b*b) := by rw [w.square b hb,mul_one]
           _ = b := by rw [← mul_assoc,h,one_mul]
  intro x
  have hm := w.span x
  generalize z.eval x = c at hm ⊢
  induction hm using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy => rw [add_sq K,hx,hy,map_add,add_sq K,map_add]
  | smul t b _ hb => rw [smul_pow,hb,map_smul,smul_eq_mul,mul_pow,map_mul,Algebra.smul_def]
  | mem b hb => rw [sq,w.square b hb,(w.group b hb).one,one_pow,map_one]

end PhaseTwo.ManuscriptOrbit.Translation
