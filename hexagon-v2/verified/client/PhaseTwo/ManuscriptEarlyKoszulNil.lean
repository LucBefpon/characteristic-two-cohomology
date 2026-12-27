import PhaseTwo.ManuscriptEarlyKoszulAnnihilator

/-! # A finite bound for powers in a homogeneous ideal -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Field K] [CommRing A] [Algebra K A]

open scoped Pointwise
variable {U V T : Submodule K A} {Z : ℕ → Submodule K A} {m n : ℕ}

theorem mult_le {W D : Submodule K A} (h : U ≤ W) (k : V ≤ D) : U*V ≤ W*D :=
  Submodule.mul_le.mpr fun _ hx _ hy => Submodule.mul_mem_mul (h hx) (k hy)

theorem power_le (h : U ≤ V) (n : ℕ) : U^n ≤ V^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero]
  | succ n ih => rw [pow_succ,pow_succ];exact mult_le ih h

theorem ann_two (hZ : ∀ n k, Z n * T^k ≤ Z (n+k)) (hu : U ≤ T) (hv : V ≤ T)
    (hm : U^m ≤ Z m) (hn : V^n ≤ Z n) (i j : ℕ) (h : m+n ≤ i+j) :
    U^i * V^j ≤ Z (i+j) := by
  by_cases he : m ≤ i
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add,mul_assoc,add_assoc]
    exact (mult_le hm ((mult_le (power_le hu _) (power_le hv _)).trans (pow_add T k j).ge)).trans
      (hZ _ _)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (by omega : n ≤ j)
  rw [mul_comm,add_comm i,pow_add,mul_assoc,add_assoc]
  exact (mult_le hn ((mult_le (power_le hv _) (power_le hu _)).trans (pow_add T k i).ge)).trans
    (hZ _ _)

theorem ann_mix (hZ : ∀ n k, Z n * T^k ≤ Z (n+k)) (hu : U ≤ T) (hv : V ≤ T)
    (hm : U^m ≤ Z m) (hn : V^n ≤ Z n) (k i j : ℕ) (h : m+n ≤ i+j+k) :
    (U^i*V^j)*(U ⊔ V)^k ≤ Z (i+j+k) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero,mul_one,add_zero]
    exact ann_two hZ hu hv hm hn i j (by omega)
  | succ k ih =>
    rw [pow_succ',← mul_assoc,Submodule.mul_sup,Submodule.sup_mul]
    apply sup_le
    · rw [mul_right_comm (U^i) (V^j),← pow_succ,show i+j+(k+1) = (i+1)+j+k by omega]
      exact ih _ _ (by omega)
    · rw [mul_assoc (U^i) (V^j),← pow_succ,show i+j+(k+1) = i+(j+1)+k by omega]
      exact ih _ _ (by omega)

theorem nil_bound (hZ : ∀ n k, Z n * T^k ≤ Z (n+k))
    (hx : ∀ x ∈ T, ∃ m : ℕ, 0 < m ∧ x^m ∈ Z m) (s : Finset A)
    (hs : ∀ x ∈ s, x ∈ T) : ∃ m : ℕ, 0 < m ∧ (Submodule.span K (s : Set A))^m ≤ Z m := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨1,by decide,?_⟩
    rw [Finset.coe_empty,Submodule.span_empty,pow_one]
    exact bot_le
  | @insert x s _ ih =>
    obtain ⟨m,hm,he⟩ := hx x (hs _ (Finset.mem_insert_self _ _))
    have h' : ∀ y ∈ s, y ∈ T := fun y hy => hs _ (Finset.mem_insert_of_mem hy)
    obtain ⟨n,hn,hv⟩ := ih h'
    have hi : (Submodule.span K {x})^m ≤ Z m := by
      rw [Submodule.span_pow,Set.singleton_pow]
      exact (Submodule.span_singleton_le_iff_mem _ _).mpr he
    have hu : Submodule.span K {x} ≤ T :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (hs _ (Finset.mem_insert_self _ _))
    have hk : Submodule.span K (s : Set A) ≤ T := Submodule.span_le.mpr fun y hy => h' y hy
    refine ⟨m+n,by omega,?_⟩
    rw [Finset.coe_insert,Submodule.span_insert]
    simpa only [pow_zero,one_mul,zero_add] using ann_mix hZ hu hk hi hv (m+n) 0 0 (by omega)

end
end PhaseTwo.Manuscript.Koszul
