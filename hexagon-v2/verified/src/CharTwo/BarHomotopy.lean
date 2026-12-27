import CharTwo.BarHomotopyStep

/-!
# A nullhomotopy in every degree

The finite approximations agree on bounded inputs, so there is an
algebra-linear homotopy on the whole direct sum. For a homogeneous
chain map the constructed homotopy has the required degree, one less
than the degree of the map.
-/
namespace CharTwo.Bar.Resolution
noncomputable section
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

/-- A relative homotopy of cohomological degree `q-1`. The zeroth
input summand maps to zero, also when `q=0`. -/
def Relative (S : E ε) (q : ℕ) : Prop :=
  (∀ x ∈ term ε 0, S x = 0) ∧ ∀ n, ∀ x ∈ term ε (n+1), S x ∈ term ε (n+q)

theorem adjust_relative {F : E ε} {q : ℕ} (hF : Raises ε F q) : Relative ε (adjust ε F) q := by
  refine ⟨fun _ hx => adjust_zero ε F hx, ?_⟩
  intro n x hx a
  rw [adjust_apply]
  exact (mem_term ε).mp (hF n _ (contract_mem ε ((term ε _).smul_mem a hx))) 1

variable [Module.Finite K A]

theorem relative_diff {S : E ε} {q : ℕ} (hS : Relative ε S q) :
    Raises ε (diff ε S) q := by
  intro n x hx
  rw [diff_apply]
  apply Submodule.add_mem
  · cases n with
    | zero => rw [hS.1 x hx, map_zero]; exact Submodule.zero_mem _
    | succ n =>
      rw [Nat.succ_add]
      exact δ_mem ε (hS.2 n x hx)
  · exact hS.2 n _ (δ_mem ε hx)

omit [Module.Finite K A] in
theorem raises_sub {F G : E ε} {q : ℕ} (hF : Raises ε F q) (hG : Raises ε G q) :
    Raises ε (F - G) q := fun n x hx => (term ε _).sub_mem (hF n x hx) (hG n x hx)

theorem approx_relative {F : E ε} {q : ℕ} (hF : Raises ε F q) (n : ℕ) :
    Relative ε (approx ε F n) q := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ _ => Submodule.zero_mem _⟩
  | succ n ih =>
    have hs : Relative ε (adjust ε (residual ε F n)) q :=
      adjust_relative ε (raises_sub ε hF (relative_diff ε ih))
    rw [approx_succ]
    refine ⟨?_, fun m x hx => (term ε _).add_mem (ih.2 m x hx) (hs.2 m x hx)⟩
    intro x hx
    rw [LinearMap.add_apply, ih.1 _ hx, hs.1 _ hx, zero_add]

variable [CharP K 2]

def limitValue (F : E ε) (x : I ε) := approx ε F (bounded ε x).choose x

variable {F : E ε} (hc : diff ε F = 0) (hb : base ε F = 0)
include hc hb

theorem limitValue_eq {x : I ε} {n : ℕ} (hx : AtMost ε x n) :
    limitValue ε F x = approx ε F n x := by
  unfold limitValue
  rcases le_total n (bounded ε x).choose with h | h
  · exact approx_stable ε hc hb hx h
  · exact (approx_stable ε hc hb (bounded ε x).choose_spec h).symm

/-- The stabilized, algebra-linear homotopy. No infinite sums occur. -/
def homotopy : E ε where
  toFun := limitValue ε F
  map_add' x y := by
    obtain ⟨m, hx⟩ := bounded ε x
    obtain ⟨n, hy⟩ := bounded ε y
    have hx' := atMost_mono ε hx (le_max_left m n)
    have hy' := atMost_mono ε hy (le_max_right m n)
    rw [limitValue_eq ε hc hb (atMost_add ε hx' hy'), limitValue_eq ε hc hb hx',
      limitValue_eq ε hc hb hy', map_add]
  map_smul' a x := by
    obtain ⟨n, hx⟩ := bounded ε x
    rw [limitValue_eq ε hc hb (atMost_act ε hx a), limitValue_eq ε hc hb hx, map_smul]
    rfl

theorem homotopy_eq {x : I ε} {n : ℕ} (hx : AtMost ε x n) :
    homotopy ε hc hb x = approx ε F n x := limitValue_eq ε hc hb hx

theorem homotopy_relative {q : ℕ} (hF : Raises ε F q) :
    Relative ε (homotopy ε hc hb) q := by
  constructor
  · intro x hx
    rw [homotopy_eq ε hc hb (term_atMost ε hx)]
    rfl
  · intro n x hx
    rw [homotopy_eq ε hc hb (term_atMost ε hx)]
    exact (approx_relative ε hF _).2 n x hx

/-- Vanishing on the trivial module suffices for a nullhomotopy. -/
theorem diff_homotopy : diff ε (homotopy ε hc hb) = F := by
  apply LinearMap.ext
  intro x
  obtain ⟨n, hx⟩ := bounded ε x
  have hz := residual_vanish ε hc hb (n+1) n (Nat.lt_succ_self _) x hx
  rw [residual, LinearMap.sub_apply, sub_eq_zero] at hz
  rw [diff_apply, homotopy_eq ε hc hb (atMost_mono ε hx (Nat.le_succ n)),
    homotopy_eq ε hc hb (δ_atMost ε hx)]
  exact hz.symm

omit hb in
theorem homotopic_lift :
    ∃ S : E ε, diff ε S = F - lift ε (base ε F) ∧
      ∀ q, Raises ε F q → Relative ε S q := by
  have h₁ : diff ε (F - lift ε (base ε F)) = 0 := by
    rw [map_sub, diff_lift, ← base_diff, hc, map_zero, map_zero, sub_zero]
  have h₂ : base ε (F - lift ε (base ε F)) = 0 := by rw [map_sub, base_lift, sub_self]
  exact ⟨homotopy ε h₁ h₂, diff_homotopy ε h₁ h₂, fun _ hF =>
    homotopy_relative ε h₁ h₂ (raises_sub ε hF (lift_degree ε (base_mem ε hF)))⟩

end
end CharTwo.Bar.Resolution
