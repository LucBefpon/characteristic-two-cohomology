import CharTwo.PBW
import CharTwo.HaarSpec

/-!
# Uniqueness of an infinitesimal integral

For a finite height-one group, a linear form annihilating the images
of all invariant vector fields is determined by its value on the top
square-free coordinate monomial. The proof uses the identity ideal
filtration and its tangent operators.
-/

noncomputable section
namespace CharTwo.AffineGroup.Parameters

set_option autoImplicit false

variable {K A ι : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {b : Module.Basis ι K G.lie}
    (p : G.Parameters b) (hsq : ∀ x ∈ G.m, x ^ 2 = 0)
    {μ : A →ₗ[K] K} {k : ℕ}

include hsq

private theorem mul_high (h : ∀ s : Finset ι, k ≤ s.card → μ (p.mono s) = 0)
    (u s : Finset ι) (hs : k ≤ s.card) : μ (p.mono u * p.mono s) = 0 := by
  classical
  induction u using Finset.induction_on generalizing s with
  | empty => rw [p.mono_empty,one_mul,h s hs]
  | @insert i u hi ih =>
    have heu : p.mono (insert i u) = p.c i * p.mono u := Finset.prod_insert hi
    rw [heu, mul_comm (p.c i), mul_assoc]
    by_cases his : i ∈ s
    · have he : p.mono s = p.c i * p.mono (s.erase i) := (Finset.mul_prod_erase s p.c his).symm
      rw [he, ← mul_assoc (p.c i), ← pow_two, hsq _ (p.mem i), zero_mul, mul_zero, map_zero]
    · have he : p.mono (insert i s) = p.c i * p.mono s := Finset.prod_insert his
      rw [← he]
      exact ih _ (hs.trans (Finset.card_le_card (Finset.subset_insert _ _)))

variable [Module.Finite K A]

private theorem mul_high_any (h : ∀ s : Finset ι, k ≤ s.card → μ (p.mono s) = 0)
    (x : A) (s : Finset ι) (hs : k ≤ s.card) : μ (x * p.mono s) = 0 := by
  have hx : x ∈ p.monomials := by rw [p.monomials_eq_top hsq]; trivial
  change x ∈ Submodule.span K (Set.range p.mono) at hx
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨u,rfl⟩ := hx; exact p.mul_high hsq h u s hs
  | zero => rw [zero_mul,map_zero]
  | add x y _ _ hx hy => rw [add_mul,map_add,hx,hy,zero_add]
  | smul c x _ hx => rw [smul_mul_assoc,map_smul,hx,smul_zero]

private theorem test_power_aux (h : ∀ s : Finset ι, k ≤ s.card → μ (p.mono s) = 0)
    (n : ℕ) (x : A) (hx : x ∈ G.m ^ n)
    (s : Finset ι) (hs : k ≤ n + s.card) : μ (x * p.mono s) = 0 := by
  classical
  induction n generalizing x s with
  | zero =>
    rw [zero_add] at hs
    exact p.mul_high_any hsq h x s hs
  | succ n ih =>
    rw [pow_succ'] at hx
    refine Submodule.smul_induction_on hx ?_ (fun _ _ ha hb => by rw [add_mul,map_add,ha,hb,zero_add])
    intro a ha y hy
    have haa : a ∈ Submodule.span A (Set.range p.c) := p.ideal_span hsq ha
    clear ha
    rw [smul_eq_mul]
    revert y
    induction haa using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i,rfl⟩ := ha
      intro y hy
      rw [mul_comm (p.c i), mul_assoc]
      by_cases hi : i ∈ s
      · have he : p.mono s = p.c i * p.mono (s.erase i) := (Finset.mul_prod_erase s p.c hi).symm
        rw [he, ← mul_assoc (p.c i), ← pow_two, hsq _ (p.mem i), zero_mul, mul_zero, map_zero]
      · have he : p.mono (insert i s) = p.c i * p.mono s := Finset.prod_insert hi
        rw [← he]
        apply ih _ hy
        rw [Finset.card_insert_of_notMem hi]
        omega
    | zero => intro y hy; rw [zero_mul,zero_mul,map_zero]
    | add a a' _ _ ha ha' =>
      intro y hy
      rw [add_mul,add_mul,map_add,ha y hy,ha' y hy,zero_add]
    | smul c a _ ha =>
      intro y hy
      rw [smul_eq_mul,mul_comm c,mul_assoc a c y]
      exact ha _ ((G.m ^ n).mul_mem_left _ hy)

theorem test_power (h : ∀ s : Finset ι, k ≤ s.card → μ (p.mono s) = 0)
    (x : A) (hx : x ∈ G.m ^ k) : μ x = 0 := by
  simpa using p.test_power_aux hsq h k x hx ∅ (Nat.le_add_right _ _)

variable [Fintype ι]

/-- For an invariant linear form it suffices to test the top coordinate. -/
theorem integral_zero (hi : ∀ v : G.lie, ∀ x : A, μ (v.val.op x) = 0)
    (ht : μ (p.mono Finset.univ) = 0) (x : A) : μ x = 0 := by
  classical
  have hm (n : ℕ) (s : Finset ι) (hn : Fintype.card ι ≤ n + s.card) : μ (p.mono s) = 0 := by
    induction n generalizing s with
    | zero =>
      have he : s = Finset.univ := Finset.eq_univ_of_card s (le_antisymm
        (Finset.card_le_univ s) (by simpa using hn))
      exact he.symm ▸ ht
    | succ n ih =>
      by_cases htop : s = Finset.univ
      · exact htop.symm ▸ ht
      obtain ⟨i,hi'⟩ := not_forall.mp (mt Finset.eq_univ_of_forall htop)
      have hdeg := p.op_mono_present i (insert i s) (Finset.mem_insert_self i _)
      rw [Finset.erase_insert hi',Finset.card_insert_of_notMem hi'] at hdeg
      have hz := p.test_power hsq (μ := μ) (k := s.card+1) (fun t ht => ih t (by omega)) _ hdeg
      rwa [map_sub,hi,zero_sub,neg_eq_zero] at hz
  exact p.test_power hsq (k := 0) (μ := μ)
    (fun s _ => hm (Fintype.card ι) s (Nat.le_add_right _ _)) x
    (by rw [pow_zero,Ideal.one_eq_top]; trivial)

end CharTwo.AffineGroup.Parameters
