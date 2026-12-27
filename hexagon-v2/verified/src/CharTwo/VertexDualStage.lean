import CharTwo.VertexDualLift

/-!
# Comparing top classes with the residue by powers of parameters

For n parameters of degree d the m-th stage shifts degree by m d n.
The comparison records the kernel, multiplication and the transition
to the next stage. Its construction starts with the augmentation of
the actual coinduced resolution.
-/

noncomputable section
namespace CharTwo.Vertex.Duality

open Canonical Free Regular
set_option autoImplicit false

variable {σ K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {S : Finset σ} {d m n : ℕ} {i : σ} {j : ℤ}
    {r : σ → R} {x : R}

abbrev shift (d m n : ℕ) : ℤ := amount d m * n

theorem shift_add (d m n : ℕ) : shift d m (n+1) = amount d m + shift d m n := by
  rw [shift,shift,Nat.cast_succ,mul_add,mul_one,add_comm]

theorem shift_next (d m n : ℕ) : shift d (m+1) n = shift d m n + (d : ℤ)*n := by
  simp only [shift,amount,Nat.cast_succ,add_mul,one_mul]

def powerIdeal (r : σ → R) (S : Finset σ) (m : ℕ) := generated (fun i => r i ^ m) S

theorem power_empty : powerIdeal r ∅ m = ⊥ := by
  simp [powerIdeal,generated]

theorem power_insert [DecidableEq σ] :
    x ∈ powerIdeal r (insert i S) m ↔ ∃ a : R, x-r i^m*a ∈ powerIdeal r S m := by
  rw [powerIdeal,generated,Finset.coe_insert,Set.image_insert_eq,Ideal.mem_span_insert]
  constructor
  · rintro ⟨a,b,hb,rfl⟩
    exact ⟨a,by rw [mul_comm a,add_sub_cancel_left];exact hb⟩
  rintro ⟨a,ha⟩
  exact ⟨a,_,ha,by rw [mul_comm a,add_sub_cancel]⟩

theorem power_projection (G : Grading (algebraMap K R) (Degree U))
    (hr : ∀ i, r i ∈ U.space d) (hx : x ∈ powerIdeal r S m) (q : ℤ) :
    G.proj q x ∈ powerIdeal r S m := by
  classical
  induction S using Finset.induction_on generalizing x with
  | empty =>
    rw [power_empty,Submodule.mem_bot] at hx
    rw [hx,map_zero]
    exact Ideal.zero_mem _
  | insert i S _ ih =>
    obtain ⟨a,ha⟩ := power_insert.mp hx
    have ht := ih ha
    rw [map_sub,G.times (G.power (hr i) m)] at ht
    exact power_insert.mpr ⟨_,ht⟩

theorem power_homogeneous [DecidableEq σ] (G : Grading (algebraMap K R) (Degree U))
    (hr : ∀ i, r i ∈ U.space d) (hx : x ∈ powerIdeal r (insert i S) m)
    (hg : x ∈ U.space j) :
    ∃ a ∈ U.space (j-amount d m), x-r i^m*a ∈ powerIdeal r S m := by
  obtain ⟨a,ha⟩ := power_insert.mp hx
  have h := power_projection G hr ha j
  rw [map_sub,G.fixed hg,G.times (G.power (hr i) m)] at h
  exact ⟨_,G.homogeneous _ _,h⟩

/-- Top classes of power-annihilated subcomplexes in all powers at once. -/
structure Model (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ) (d n : ℕ) where
  card : S.card = n
  rep : ℕ → R →ₗ[K] Term K R n
  above : Above U r S n
  cycle {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m n) → rep m x ∈ closed U r S m n j
  onto {m : ℕ} {j : ℤ} {z : Term K R n} : z ∈ closed U r S m n j →
    ∃ x ∈ U.space (j+shift d m n), z-rep m x ∈ boundary U r S m n j
  kernel {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m n) →
    (rep m x ∈ boundary U r S m n j ↔ x ∈ powerIdeal r S m)
  multiply {m : ℕ} {j k : ℤ} {x a : R} : x ∈ U.space (j+shift d m n) → a ∈ U.space k →
    a • rep m x - rep m (a*x) ∈ boundary U r S m n (k+j)
  advance {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m n) →
    rep m x - rep (m+1) ((∏ i ∈ S, r i)*x) ∈ boundary U r S (m+1) n j

variable [CharP K 2]

def empty (U : IndexedAlgebra K R ℤ) (r : σ → R) (d : ℕ) : Model U r ∅ d 0 where
  card := rfl
  rep _ := (differential K R 0).restrictScalars K
  above := above_empty
  cycle := by
    intro m j x hx
    simp only [shift,Nat.cast_zero,mul_zero,add_zero] at hx
    exact mem_closed.mpr ⟨⟨homogeneous_d U (n := 0) hx,by simp⟩,square K R 0 x⟩
  onto := by
    intro m j z hz
    obtain ⟨x,hx,he⟩ := homogeneous_exact U hz.1.1 (mem_closed.mp hz).2
    simp only [shift,Nat.cast_zero,mul_zero,add_zero]
    exact ⟨x,hx,by erw [he,sub_self];exact Submodule.zero_mem _⟩
  kernel := by
    intro m j x _
    rw [boundary_zero,power_empty,Submodule.mem_bot,Submodule.mem_bot]
    exact map_eq_zero_iff _ (start_injective K R)
  multiply := by
    intro m j k x a _ _
    change a • differential K R 0 x - differential K R 0 (a • x) ∈ _
    erw [map_smul,sub_self]
    exact Submodule.zero_mem _
  advance := by
    intro m j x _
    rw [Finset.prod_empty,one_mul,sub_self]
    exact Submodule.zero_mem _

end CharTwo.Vertex.Duality
