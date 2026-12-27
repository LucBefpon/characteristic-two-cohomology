import Frontier.LiftStatement

/-! # A strict prime-chain comparison for maps whose image contains powers -/
namespace Frontier.Lift
set_option autoImplicit false

section
variable {A C : Type} [CommRing A] [CommRing C] (f : A →+* C)

def pull (P : PrimeSpectrum C) : PrimeSpectrum A :=
  ⟨Ideal.comap f P.asIdeal, inferInstance⟩

theorem reflect_le
    (hp : ∀ x : C, ∃ (y : A) (n : ℕ), 0 < n ∧ f y = x ^ n)
    {P Q : PrimeSpectrum C} (hle : pull f P ≤ pull f Q) : P ≤ Q := by
  change P.asIdeal ≤ Q.asIdeal
  intro x hx
  obtain ⟨y,n,hn,he⟩ := hp x
  have h : y ∈ Ideal.comap f P.asIdeal := by
    rw [Ideal.mem_comap, he]
    exact P.asIdeal.pow_mem_of_mem hx n hn
  have h' : y ∈ Ideal.comap f Q.asIdeal := hle h
  rw [Ideal.mem_comap, he] at h'
  exact Q.isPrime.mem_of_pow_mem n h'

theorem strict_pull
    (hp : ∀ x : C, ∃ (y : A) (n : ℕ), 0 < n ∧ f y = x ^ n) :
    StrictMono (pull f) := by
  intro P Q h
  refine lt_of_le_not_ge ?_ (fun h' => h.not_ge (reflect_le f hp h'))
  exact Ideal.comap_mono (f := f) (K := P.asIdeal) (L := Q.asIdeal) h.le

variable [IsDomain A]

def origin : PrimeSpectrum A := ⟨⊥, inferInstance⟩

theorem origin_lt {x : A} (hx : x ≠ 0) (hz : f x = 0) (P : PrimeSpectrum C) :
    origin < pull f P := by
  change (⊥ : Ideal A) < Ideal.comap f P.asIdeal
  refine lt_of_le_not_ge bot_le (fun h => hx (Ideal.mem_bot.mp (h ?_)))
  rw [Ideal.mem_comap, hz]
  exact P.asIdeal.zero_mem

/-- If the kernel contains x ≠ 0, contract the entire prime chain and
prepend the zero prime. This also treats a chain of length zero. -/
theorem one_more
    (hp : ∀ z : C, ∃ (y : A) (n : ℕ), 0 < n ∧ f y = z ^ n)
    {x : A} (hx : x ≠ 0) (hz : f x = 0) (p : LTSeries (PrimeSpectrum C)) :
    ∃ q : LTSeries (PrimeSpectrum A), q.length = p.length + 1 := by
  let p' := p.map (pull f) (strict_pull f hp)
  have hh : origin < p'.head := by
    dsimp only [p']
    rw [LTSeries.head_map]
    exact origin_lt f hx hz _
  refine ⟨p'.cons origin hh, ?_⟩
  change 0 + p.length + 1 = p.length + 1
  rw [Nat.zero_add]

end

theorem dimension : dimensionStatement := by
  intro A C _ _ _ f d hp ha hc
  have bound : ∀ l : LTSeries (PrimeSpectrum A), l.length < d+1 :=
    Order.krullDim_lt_coe_iff.mp ha
  have kill : ∀ x, f x = 0 → x = 0 := by
    intro x hz
    by_contra hx
    apply not_lt_of_ge hc
    apply Order.krullDim_lt_coe_iff.mpr
    intro p
    obtain ⟨q,hq⟩ := one_more f hp hx hz p
    have h := bound q
    rw [hq] at h
    exact Nat.lt_of_succ_lt_succ h
  intro x y h
  exact sub_eq_zero.mp (kill (x-y) (by rw [map_sub,h,sub_self]))

end Frontier.Lift
