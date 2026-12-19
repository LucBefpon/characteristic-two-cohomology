import CharTwo.BarNerveMap
import CharTwo.BarNerveRegular
import CharTwo.BarScalarCochain
import CharTwo.TensorCoefficients

/-!
# Tensor coordinates of a full bar cochain
Slicing the first factor against a distribution evaluates the
corresponding first argument. This characterizes the coordinates
without reference to the auxiliary basis.
-/
namespace CharTwo.Bar.Nerve
noncomputable section
open scoped TensorProduct
open AffineGroup
open Algebra.TensorProduct (includeLeft includeRight productMap productMap_apply_tmul)
variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] {G : AffineGroup K A}
open Cochain
variable [Module.Finite K A]

abbrev bvec (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A] :=
  Module.finBasis K A

def functional (G : AffineGroup K A) (i : Fin (Module.finrank K A)) : G.Dual :=
  Dual.ofLin G ((bvec K A).dualBasis i)

theorem dual_expand (u : G.Dual) :
    (∑ i, u.lin (bvec K A i) • functional G i) = u := by
  apply (Dual.equiv G).injective
  rw [map_sum]
  simp only [map_smul]
  change (∑ i, u.lin (bvec K A i) • (bvec K A).dualBasis i) = u.lin
  simpa only [Module.Basis.dualBasis_repr] using (bvec K A).dualBasis.sum_repr u.lin

omit [Module.Finite K A] in
def testLetter (G : AffineGroup K A) (a : A) : G.Dual →ₗ[K] K where
  toFun u := u.lin a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Module.Finite K A] in
theorem shift_letter_mul (a : A) (f : Cochain K G.Dual) (u : G.Dual) :
    shift u (letter (testLetter G a) * f) = u.lin a • f :=
  Cochain.ext (letter_mul_cons _ _ _)

def first (f : Cochain K G.Dual) : G.Dual →ₗ[K] Cochain K G.Dual where
  toFun u := shift u f
  map_add' u v := shift_add u v f
  map_smul' c u := shift_smul c u f

/-- A regular function on the power with n factors. -/
def tensor (f : Cochain K G.Dual) : (n : ℕ) → Power K A n
  | 0 => f []
  | n+1 => ∑ i, (bvec K A i) ⊗ₜ[K] tensor (shift (functional G i) f) n

theorem tensor_add (f g : Cochain K G.Dual) (n : ℕ) :
    tensor (f+g) n = tensor f n + tensor g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tensor, tensor, tensor]
    simp only [shift_sum, ih, TensorProduct.tmul_add]
    exact Finset.sum_add_distrib

theorem tensor_smul (c : K) (f : Cochain K G.Dual) (n : ℕ) :
    tensor (c • f) n = c • tensor f n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [tensor, tensor]
    simp only [shift_scale, ih, TensorProduct.tmul_smul]
    exact Finset.smul_sum.symm

def coefficient (G : AffineGroup K A) (n : ℕ) : Cochain K G.Dual →ₗ[K] Power K A n where
  toFun f := tensor f n
  map_add' f g := tensor_add f g n
  map_smul' c f := tensor_smul c f n

@[simp] theorem coefficient_zero (f : Cochain K G.Dual) : coefficient G 0 f = f [] := rfl

theorem coefficient_succ (f : Cochain K G.Dual) (n : ℕ) :
    coefficient G (n+1) f =
      ∑ i, (bvec K A i) ⊗ₜ[K] coefficient G n (shift (functional G i) f) :=
  tensor.eq_2 f n

/-- Canonical contraction identity. -/
theorem slice_coefficient (f : Cochain K G.Dual) (u : G.Dual) (n : ℕ) :
    slice u.lin (coefficient G (n+1) f) = coefficient G n (shift u f) := by
  rw [coefficient_succ, map_sum]
  calc
    _ = coefficient G n (first f (∑ i, u.lin (bvec K A i) • functional G i)) := by
      simp only [map_sum, map_smul, slice_tmul]
      rfl
    _ = _ := by rw [dual_expand]; rfl

theorem coefficient_eq_iff (f g : Cochain K G.Dual) (n : ℕ) :
    coefficient G n f = coefficient G n g ↔
      ∀ l : List G.Dual, l.length = n → f l = g l := by
  induction n generalizing f g with
  | zero =>
    exact ⟨fun h l hl => by rw [List.length_eq_zero_iff.mp hl]; exact h,
      fun h => h [] rfl⟩
  | succ n ih =>
    constructor
    · intro h l hl
      cases l with
      | nil => simp at hl
      | cons u l =>
        have e := congrArg (slice (B := Power K A n) u.lin) h
        rw [slice_coefficient, slice_coefficient] at e
        exact (ih _ _).mp e l (Nat.succ.inj hl)
    · intro h
      apply slice_ext
      intro u
      change slice (Dual.ofLin G u).lin (coefficient G (n+1) f) =
        slice (Dual.ofLin G u).lin (coefficient G (n+1) g)
      rw [slice_coefficient, slice_coefficient]
      exact (ih _ _).mpr (fun l hl => h (_ :: l) (by simp [hl]))

theorem coefficient_zero_iff (f : Cochain K G.Dual) (n : ℕ) :
    coefficient G n f = 0 ↔ ∀ l : List G.Dual, l.length = n → f l = 0 := by
  simpa only [map_zero, Cochain.zero_apply] using coefficient_eq_iff f 0 n

theorem coefficient_other {n m : ℕ} {f : Cochain K G.Dual} (hf : f ∈ piece K G.Dual n)
    (hm : m ≠ n) : coefficient G m f = 0 :=
  (coefficient_zero_iff f m).mpr fun l hl => mem_piece.mp hf l (hl ▸ hm)

theorem coefficient_letter_mul (a : A) (f : Cochain K G.Dual) (n : ℕ) :
    coefficient G (n+1) (letter (testLetter G a) * f) = a ⊗ₜ[K] coefficient G n f := by
  apply slice_ext
  intro u
  change slice (Dual.ofLin G u).lin (coefficient G (n+1) (letter (testLetter G a) * f)) = _
  rw [slice_coefficient, shift_letter_mul, map_smul, slice_tmul]
  rfl

theorem coefficient_onto (G : AffineGroup K A) (n : ℕ) (x : Power K A n) :
    ∃ f : Cochain K G.Dual, f ∈ piece K G.Dual n ∧ coefficient G n f = x := by
  induction n with
  | zero =>
    change K at x
    refine ⟨(x : K) • (1 : Cochain K G.Dual), (piece K G.Dual 0).smul_mem (x : K) one_mem_piece, ?_⟩
    change (x : K) * 1 = _
    rw [mul_one]
  | succ n ih =>
    induction x using TensorProduct.inductionOn with
    | tmul a z =>
      obtain ⟨f,hf,rfl⟩ := ih z
      exact ⟨letter (testLetter G a) * f,
        by simpa only [add_comm 1 n] using mul_mem_piece (letter_mem (testLetter G a)) hf,
        coefficient_letter_mul _ _ _⟩
    | add x y hx hy =>
      obtain ⟨f,hf,rfl⟩ := hx
      obtain ⟨g,hg,rfl⟩ := hy
      exact ⟨f + g, (piece K G.Dual _).add_mem hf hg, map_add _ _ _⟩


end
end CharTwo.Bar.Nerve
