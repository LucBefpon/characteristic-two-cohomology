import CanonicalOrbitTorsion

/-!
# Top classes with possibly nonregular homogeneous parameters

The representative of x at stage m has denominator the m-th power of
the product. Its kernel can be larger than the ideal of m-th powers.
A zero class has numerator in that ideal after some further transition.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.Regular
open CharTwo.Vertex.Duality
set_option autoImplicit false

variable {K R σ : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} {r : σ → R} {S : Finset σ}
    {d n m l : ℕ} {j k q : ℤ} {x a : R} {i : σ}

def AboveUnion (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ) (n : ℕ) : Prop :=
  ∀ {t : ℕ} {j : ℤ} {z : Term K R t}, n < t → z ∈ terms U r S t j →
    δ K R t z = 0 → z ∈ bounds U r S t j

structure Residues (U : IndexedAlgebra K R ℤ) (r : σ → R) (S : Finset σ) (d n : ℕ) where
  card : S.card = n
  rep : ℕ → R →ₗ[K] Term K R n
  above : AboveUnion U r S n
  cycle {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m n) →
    rep m x ∈ terms U r S n j ∧ δ K R n (rep m x) = 0
  onto {j : ℤ} {z : Term K R n} : z ∈ terms U r S n j → δ K R n z = 0 →
    ∀ b : ℕ, ∃ m ≥ b, ∃ x ∈ U.space (j+shift d m n), z-rep m x ∈ bounds U r S n j
  kill {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m n) →
    x ∈ powerIdeal r S m → rep m x ∈ bounds U r S n j
  detect {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m n) →
    rep m x ∈ bounds U r S n j →
      ∃ t : ℕ, (∏ i ∈ S, r i)^t*x ∈ powerIdeal r S (m+t)
  multiply {m : ℕ} {j k : ℤ} {x a : R} : x ∈ U.space (j+shift d m n) → a ∈ U.space k →
    a • rep m x - rep m (a*x) ∈ bounds U r S n (k+j)
  advance {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m n) →
    rep m x - rep (m+1) ((∏ i ∈ S, r i)*x) ∈ bounds U r S n j

def origin [CharP K 2] (U : IndexedAlgebra K R ℤ) (r : σ → R) (d : ℕ) :
    Residues U r ∅ d 0 where
  card := rfl
  rep _ := (differential K R 0).restrictScalars K
  above := by
    rintro t j z ht ⟨m,h⟩ he
    exact ⟨m,above_empty ht (mem_closed.mpr ⟨h,he⟩)⟩
  cycle := by
    intro m j x hx
    simp only [shift,Nat.cast_zero,mul_zero,add_zero] at hx
    exact ⟨⟨0,homogeneous_d U (n := 0) hx,by simp⟩,square K R _ _⟩
  onto := by
    rintro j z ⟨m,h⟩ he b
    obtain ⟨x,hx,ht⟩ := homogeneous_exact U h.1 he
    refine ⟨b,le_rfl,x,?_,?_⟩
    · simp only [shift,Nat.cast_zero,mul_zero,add_zero]
      exact hx
    erw [ht,sub_self]
    exact Submodule.zero_mem _
  kill := by
    intro m j x _ h
    rw [power_empty,Submodule.mem_bot] at h
    erw [h,map_zero]
    exact Submodule.zero_mem _
  detect := by
    intro m j x _ h
    rw [bounds_zero,Submodule.mem_bot] at h
    have he : x = 0 := (map_eq_zero_iff _ (start_injective K R)).mp h
    refine ⟨0,?_⟩
    rw [he,mul_zero]
    exact Ideal.zero_mem _
  multiply := by
    intro m j k x a _ _
    change a • differential K R 0 x - differential K R 0 (a • x) ∈ _
    erw [map_smul,sub_self]
    exact Submodule.zero_mem _
  advance := by
    intro m j x _
    rw [Finset.prod_empty,one_mul,sub_self]
    exact Submodule.zero_mem _

theorem prod_mem (L : Internal U) (hr : ∀ i, r i ∈ U.space d)
    (hc : S.card = n) : ∏ i ∈ S, r i ∈ U.space ((d : ℤ)*n) := by
  have h := L.prod (q := fun _ => (d : ℤ)) (u := r) S hr
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm,hc] at h
  exact h

theorem step_mem (L : Internal U) (hr : ∀ i, r i ∈ U.space d) (hc : S.card = n)
    (hx : x ∈ U.space (j+shift d m n)) :
    (∏ i ∈ S, r i)*x ∈ U.space (j+shift d (m+1) n) := by
  rw [shift_next,show j+(shift d m n+(d:ℤ)*n) = (d:ℤ)*n+(j+shift d m n) by omega]
  exact U.mul (prod_mem L hr hc) hx

theorem advance_many (M : Residues U r S d n) (L : Internal U)
    (hr : ∀ i, r i ∈ U.space d) (hx : x ∈ U.space (j+shift d m n)) (l : ℕ) :
    (∏ i ∈ S, r i)^l*x ∈ U.space (j+shift d (m+l) n) ∧
    M.rep m x - M.rep (m+l) ((∏ i ∈ S, r i)^l*x) ∈ bounds U r S n j := by
  induction l with
  | zero =>
    rw [Nat.add_zero,pow_zero,one_mul,sub_self]
    exact ⟨hx,Submodule.zero_mem _⟩
  | succ l ih =>
    rw [Nat.add_succ,pow_succ',mul_assoc]
    refine ⟨step_mem L hr M.card ih.1,?_⟩
    have h := Submodule.add_mem _ ih.2 (M.advance ih.1)
    rwa [sub_add_sub_cancel] at h

theorem adjusted (hx : x ∈ U.space (j+shift d m (n+1))) :
    x ∈ U.space (amount d m+j+shift d m n) := by
  rwa [shift_add,show j+(amount d m+shift d m n) = amount d m+j+shift d m n by omega] at hx

variable [CharP K 2] [IsNoetherianRing R] [IsDomain R] [DecidableEq σ]

theorem above_step (L : Internal U) (hr : ∀ i, r i ∈ U.space d)
    (h0 : r i ≠ 0) (h : AboveUnion U r S n) : AboveUnion U r (insert i S) (n+1) := by
  intro t q z ht hz he
  cases t with
  | zero => omega
  | succ t =>
    obtain ⟨hs,b,hb⟩ := terms_insert.mp hz
    obtain ⟨y,hy,hy'⟩ := mem_bounds.mp (h (by omega : n < t+1) hs he)
    rw [← hy']
    refine connecting (m := b) L hr h0 hy (h (by omega : n < t)
      (terms_smul (L.power (hr i) b) hy rfl) ?_)
    rw [map_smul,hy',hb]

/-- Data for one more connecting map. There is no constraint on
the power killing the preimage in the former support. -/
structure Lift (M : Residues U r S d n) (i : σ) where
  pre : ℕ → R →ₗ[K] Term K R n
  good {m : ℕ} {j : ℤ} {x : R} : x ∈ U.space (j+shift d m (n+1)) →
    pre m x ∈ terms U r S n j ∧ r i^m • pre m x = M.rep m x

omit [CharP K 2] [DecidableEq σ] in
theorem lift_exists (M : Residues U r S d n) (L : Internal U)
    (hr : ∀ i, r i ∈ U.space d) (h0 : r i ≠ 0) : Nonempty (Lift M i) := by
  choose f hf using fun m j => divide_map L hr (L.power (hr i) m)
    (pow_ne_zero m h0) S n j
  let F (m : ℕ) (q : ℤ) := (f m (q-shift d m (n+1))).comp
    ((M.rep m).comp (U.space q).subtype)
  refine ⟨⟨fun m => L.assemble (F m),?_⟩⟩
  intro m j x hx
  rw [L.assemble_apply (F m) (⟨x,hx⟩ : U.space (j+shift d m (n+1)))]
  dsimp only [F,LinearMap.comp_apply,Submodule.subtype_apply]
  rw [add_sub_cancel_right]
  exact hf m j _ (M.cycle (adjusted hx)).1

namespace Lift
variable {M : Residues U r S d n} (B : Lift M i)

def nextRep (m : ℕ) : R →ₗ[K] Term K R (n+1) :=
  ((δ K R n).restrictScalars K).comp (B.pre m)

omit [CharP K 2] [IsNoetherianRing R] [IsDomain R] [DecidableEq σ] in
theorem next_apply (m : ℕ) (x : R) : B.nextRep m x = δ K R n (B.pre m x) := rfl

omit [IsNoetherianRing R] [IsDomain R] in
theorem cycle (hx : x ∈ U.space (j+shift d m (n+1))) :
    B.nextRep m x ∈ terms U r (insert i S) (n+1) j ∧ δ K R (n+1) (B.nextRep m x) = 0 := by
  obtain ⟨hp,he⟩ := B.good hx
  rw [next_apply]
  refine ⟨terms_insert.mpr ⟨terms_d hp,m,?_⟩,square K R _ _⟩
  rw [← map_smul,he]
  exact (M.cycle (adjusted hx)).2

end Lift
end CanonicalOrbit
