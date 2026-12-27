import PhaseTwo.RepJetSplitDivision

/-!
# Birational fourth-root extensions over an étale germ above a split ring

Only the base and intermediate algebra need finite type. A single element
of the intermediate algebra, equal to one at the mark, takes every
element of the extension back into the intermediate algebra.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]

variable {D : Type} [CommRing D] [Algebra K D] [IsDomain D]
    {i : S →ₐ[K] D} {f : B →ₐ[K] S} {v : D →ₐ[K] K}
    (hi : Function.Injective i) (hb : ∀ d : D, ∃ a b : S, b ≠ 0 ∧ i b * d = i a)
    {t : S} (ht : ∀ a b c : S, a^2 = b^2 * c → ∃ d : S, a * t = b * d)

include hi hb ht in
theorem clear_square (d : D) (hd : ∃ c : S, i c = d^2) :
    ∃ x : S, i x = i t * d := by
  obtain ⟨c,hc⟩ := hd
  obtain ⟨a,b,hb',he⟩ := hb d
  have he' : a^2 = b^2 * c := by
    apply hi
    rw [map_pow,map_mul,map_pow,hc,← he,mul_pow]
  obtain ⟨x,hx⟩ := ht _ _ _ he'
  refine ⟨x,mul_left_cancel₀ (show i b ≠ 0 from fun h => hb' (hi (h.trans (map_zero i).symm))) ?_⟩
  rw [← map_mul,← hx,map_mul,← he]
  ac_rfl

include hi hb ht in
theorem clear_fourth (h₄ : ∀ d : D, ∃ c : S, i c = d^4) : InverseAt i (t^2) := by
  refine ⟨fun a b he => congrArg (t^2 * ·) (hi he),fun d => ?_⟩
  have h₂ : ∃ c : S, i c = (d^2)^2 := by rw [← pow_mul]; exact h₄ d
  obtain ⟨x,hx⟩ := clear_square hi hb ht (d^2) h₂
  have hh : i (t*x) = (i t*d)^2 := by rw [map_mul,hx,mul_pow,sq (i t),← mul_assoc]
  obtain ⟨y,hy⟩ := clear_square hi hb ht (i t*d) ⟨t*x,hh⟩
  exact ⟨y,by rw [hy,map_pow,sq,mul_assoc]⟩

include hi hb in
theorem birational_inverse [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    [Algebra.FiniteType K S] (s : B →+ B) (hs : s 1 = 1)
    (hl : ∀ x y, s (x^2 * y) = x * s y) (h : JetAt f (v.comp i))
    (h₄ : ∀ d : D, ∃ c : S, i c = d^4) :
    ∃ t : S, v (i t) = 1 ∧ InverseAt i t := by
  obtain ⟨a,ha,hd⟩ := jet_division s hs hl h
  change v (i a) = 1 at ha
  exact ⟨a^2,by rw [map_pow,map_pow,ha,one_pow],clear_fourth hi hb hd h₄⟩

theorem jet_birational [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K B]
    [Algebra.FiniteType K S] (s : B →+ B) (hs : s 1 = 1)
    (hl : ∀ x y, s (x^2 * y) = x * s y) (h : JetAt f (v.comp i))
    (hi : Function.Injective i) (hb : ∀ d : D, ∃ a b : S, b ≠ 0 ∧ i b * d = i a)
    (h₄ : ∀ d : D, ∃ a : S, i a = d^4) : JetAt i v := by
  obtain ⟨t,ht,hinv⟩ := birational_inverse hi hb s hs hl h h₄
  exact hinv.jet (by rw [ht]; exact one_ne_zero)


end PhaseTwo.Rep
