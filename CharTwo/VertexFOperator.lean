import CharTwo.VertexFPolynomial

/-!
# One Frobenius operator detecting all nonzero elements

The operator is fixed, with a freely chosen multiplier and number
of iterations. Local detection extends across a denominator as soon
as a power of the operator detects that denominator.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

set_option autoImplicit false

variable {R S : Type} [CommRing R] [CommRing S] {f : R →+ R} {g : S →+ S}
    {a b : R} {n : ℕ}

def iterate (f : R →+ R) (n : ℕ) : R →+ R  :=
  AddMonoidHom.mk' (f^[n]) (by
    intro x y
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply',Function.iterate_succ_apply',
        ih,map_add])

theorem iterate_apply (f : R →+ R) (n : ℕ) (x : R) : iterate f n x = f^[n] x := rfl

theorem iterate_zero (x : R) : iterate f 0 x = x := rfl

theorem iterate_succ (n : ℕ) (x : R) : iterate f (n+1) x = f (iterate f n x) :=
  Function.iterate_succ_apply' _ _ _

theorem iterate_add (m n : ℕ) (x : R) : iterate f (m+n) x = iterate f m (iterate f n x) :=
  Function.iterate_add_apply _ _ _ _

theorem FLinear.iter (hf : FLinear 1 f) (n : ℕ) : FLinear n (iterate f n) := by
  induction n with
  | zero =>
    intro x y
    rw [iterate_zero,iterate_zero,pow_zero,pow_one]
  | succ n ih =>
    rw [Nat.add_comm]
    intro x y
    rw [iterate_add,iterate_add]
    exact (hf.comp ih) x y

/-- The test element a can be split by an iterate with multiplier. -/
def Reaches (f : R →+ R) (a : R) : Prop := ∃ (n : ℕ) (b : R), iterate f n (a*b) = 1

/-- A single twisted-linear operator exhibiting strong F-regularity. -/
structure Exhaustive (f : R →+ R) : Prop where
  linear : FLinear 1 f
  reaches : ∀ a, a ≠ 0 → Reaches f a
  onto : ∃ x, f x = 1

theorem Reaches.divisor (h : Reaches f a) (hb : b ∣ a) : Reaches f b := by
  obtain ⟨c,rfl⟩ := hb
  obtain ⟨n,x,hx⟩ := h
  exact ⟨n,c*x,by rw [← mul_assoc,hx]⟩

theorem Reaches.pull (hf : FLinear 1 f) (h : Reaches f b) {x : R}
    (hx : iterate f n (a*x) = b) : Reaches f a := by
  obtain ⟨m,y,hy⟩ := h
  refine ⟨m+n,x*y^(2^n),?_⟩
  rw [← mul_assoc,mul_comm _ (y^(2^n)),iterate_add,hf.iter n,hx,mul_comm y,hy]

theorem Reaches.pow (hf : FLinear 1 f) (h : Reaches f a) (n : ℕ) : Reaches f (a^n) := by
  induction n with
  | zero => rw [pow_zero];exact h.divisor (one_dvd _)
  | succ n ih =>
    obtain ⟨e,y,hy⟩ := h
    have he : iterate f e (a^(n*2^e+1)*y) = a^n := by
      rw [pow_succ,pow_mul,mul_assoc,hf.iter,hy,mul_one]
    have hn : n ≤ n * 2^e := Nat.le_mul_of_pos_right _ (by positivity)
    exact (ih.pull hf he).divisor (pow_dvd_pow a (Nat.succ_le_succ hn))

theorem Exhaustive.strong (hf : Exhaustive f) : Strong R := by
  intro c hc
  obtain ⟨e,x,hx⟩ := hf.reaches c hc
  exact ⟨e,_,(hf.linear.iter e).scale x,hx⟩

theorem Exhaustive.surjective (hf : Exhaustive f) : Function.Surjective f := by
  obtain ⟨x,hx⟩ := hf.onto
  intro y
  exact ⟨y^(2^1)*x,by rw [hf.linear,hx,mul_one]⟩

theorem Exhaustive.descend {ι : R →+* S} (hg : Exhaustive g) (hi : Function.Injective ι)
    (hf : FLinear 1 f) (hm : ∀ x, ι (f x) = g (ι x))
    (hc : ∀ x : S, ∃ (n : ℕ) (a : R), ι b ^ n * x = ι a)
    (hb : Reaches f b) (h1 : ∃ x, f x = 1) : Exhaustive f := by
  refine ⟨hf,fun a ha => ?_,h1⟩
  obtain ⟨e,y,hy⟩ := hg.reaches (ι a) (fun he => ha (hi (he.trans (map_zero _).symm)))
  obtain ⟨n,z,hz⟩ := hc y
  have hle : n ≤ n*2^e := Nat.le_mul_of_pos_right _ (by positivity)
  let x := b^(n*2^e-n)*z
  have hx : ι x = (ι b^n)^(2^e)*y := by
    rw [show x = _ from rfl,map_mul,map_pow,← hz,← mul_assoc,← pow_add,
      Nat.sub_add_cancel hle,pow_mul]
  have he : ∀ i t, ι (iterate f i t) = iterate g i (ι t) := by
    intro i t
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ,iterate_succ,hm,ih]
  apply (hb.pow hf n).pull hf (n := e) (x := x)
  apply hi
  rw [he,map_mul,hx,mul_left_comm,hg.linear.iter e,hy,mul_one,map_pow]

end CharTwo.Vertex.FRegular
