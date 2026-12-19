import CharTwo.VertexTorusMaximal
import CharTwo.SymbolWeylFinite

/-!
# A common exponent for a finite collection of diagonal relations

Impose one character equation at a time. Given a cocharacter v with
nonzero pairing p against the new equation a, send t to t^p/v(a(t)).
This preserves every earlier relation and lands in the new kernel.
The argument works integrally, including for inseparable powers.
-/

noncomputable section
namespace CharTwo.Lattice.Diagonal

set_option autoImplicit false
variable {K : Type} [Field K] {r : ℕ}

def Solutions (S : Finset (Lattice r)) (x : TorusPoints K r) : Prop :=
  ∀ a ∈ S, character a x = 1

def Allowed (S : Finset (Lattice r)) (u : Lattice r) : Prop :=
  ∀ a ∈ S, pair a u = 0

def cut (K : Type) [Field K] (a v : Lattice r) : TorusPoints K r →* TorusPoints K r where
  toFun x := x ^ pair a v / cocharacter v (character a x)
  map_one' := by
    funext i
    simp [cocharacter]
  map_mul' x y := by
    funext i
    simp only [Pi.div_apply, Pi.pow_apply, Pi.mul_apply,cocharacter,character_mul,mul_zpow]
    rw [mul_div_mul_comm]

theorem cut_line (a v u : Lattice r) (z : Kˣ) :
    cut K a v (cocharacter u z) =
      cocharacter (pair a v • u - pair a u • v) z := by
  funext i
  change ((cocharacter u z ^ pair a v) i) / _ = _
  rw [Pi.pow_apply,character_pair]
  simp only [cocharacter,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,zpow_sub,← zpow_mul,
    mul_comm (u i),div_eq_mul_inv]

theorem cut_fixed {a : Lattice r} (v : Lattice r) {x : TorusPoints K r} (hx : character a x = 1) :
    cut K a v x = x ^ pair a v := by
  change _ / cocharacter v (character a x) = _
  rw [hx,show cocharacter v (1:Kˣ) = 1 by funext i;simp [cocharacter],div_one]

theorem cut_allowed {S : Finset (Lattice r)} (a : Lattice r) {v u : Lattice r}
    (hv : Allowed S v) (hu : Allowed S u) :
    Allowed (insert a S) (pair a v • u - pair a u • v) := by
  have he (b : Lattice r) :
      pair b (pair a v • u - pair a u • v) =
        pair a v * pair b u - pair a u * pair b v := by
    simp only [pair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact congrArg₂ (· - ·) (Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _))
      (Finset.sum_congr rfl (fun i _ => mul_left_comm _ _ _))
  intro b hb
  rw [he]
  rcases Finset.mem_insert.mp hb with rfl|hb
  · rw [mul_comm,sub_self]
  rw [hu b hb,hv b hb,mul_zero,mul_zero,sub_self]

theorem all_lines (U : Subgroup (TorusPoints K r))
    (h : ∀ v z, cocharacter v z ∈ U) (x : TorusPoints K r) : x ∈ U := by
  have he : ∏ i, cocharacter (unitVector i) (x i) = x := by
    funext j
    rw [Finset.prod_apply,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
    · simp [cocharacter,unitVector]
    intro i _ hi
    simp [cocharacter,unitVector,Ne.symm hi]
  rw [← he]
  exact Subgroup.prod_mem _ fun _ _ => h _ _

theorem natAbs_mem {U : Subgroup (TorusPoints K r)} {x : TorusPoints K r} {p : ℤ}
    (h : x ^ p ∈ U) : x ^ p.natAbs ∈ U := by
  rw [← zpow_natCast,Int.natCast_natAbs]
  rcases le_total 0 p with hp|hp
  · rwa [abs_of_nonneg hp]
  rw [abs_of_nonpos hp,zpow_neg]
  exact U.inv_mem h

theorem exponent (K : Type) [Field K] (S : Finset (Lattice r)) :
    ∃ n : ℕ, 0 < n ∧ ∀ U : Subgroup (TorusPoints K r),
      (∀ v, Allowed S v → ∀ z, cocharacter v z ∈ U) →
      ∀ x : TorusPoints K r, Solutions S x → x^n ∈ U := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1,by decide,fun U h x _ => ?_⟩
    rw [pow_one]
    exact all_lines U (fun v => h v (by simp [Allowed])) x
  | @insert a S _ ih =>
    obtain ⟨n,hn,ih⟩ := ih
    by_cases h : ∀ v, Allowed S v → pair a v = 0
    · refine ⟨n,hn,fun U hu x hx => ih U (fun v hv => hu v ?_) x
        (fun b hb => hx b (Finset.mem_insert_of_mem hb))⟩
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl|hb
      · exact h _ hv
      exact hv _ hb
    push Not at h
    obtain ⟨v,hv,hp⟩ := h
    refine ⟨(pair a v).natAbs*n,Nat.mul_pos (Int.natAbs_pos.mpr hp) hn,fun U hu x hx => ?_⟩
    have hh := ih (U.comap (cut K a v))
      (fun w hw z => by
        change cut K a v (cocharacter w z) ∈ U
        rw [cut_line]
        exact hu _ (cut_allowed a hv hw) z) x
      (fun b hb => hx b (Finset.mem_insert_of_mem hb))
    change cut K a v (x^n) ∈ U at hh
    rw [map_pow,cut_fixed _ (hx a (Finset.mem_insert_self a S)),
      ← zpow_natCast (x ^ pair a v),← zpow_mul] at hh
    simpa only [Int.natAbs_mul,Int.natAbs_natCast] using natAbs_mem hh

theorem uniform_exponent (K : Type) [Field K] (E : Finset (Lattice r)) :
    ∃ n : ℕ, 0 < n ∧ ∀ S ⊆ E, ∀ U : Subgroup (TorusPoints K r),
      (∀ v, Allowed S v → ∀ z, cocharacter v z ∈ U) →
      ∀ x : TorusPoints K r, Solutions S x → x^n ∈ U := by
  choose m hm he using fun S : Finset (Lattice r) => exponent K S
  refine ⟨∏ S ∈ E.powerset, m S,Finset.prod_pos (fun S _ => hm S),fun S hS U hu x hx => ?_⟩
  obtain ⟨l,hl⟩ := Finset.dvd_prod_of_mem m (Finset.mem_powerset.mpr hS)
  rw [hl,pow_mul]
  exact U.pow_mem (he S U hu x hx) l

end CharTwo.Lattice.Diagonal
