import CharTwo.HeightHull

/-! # The sharp cumulative estimate forces the entire graded isomorphism -/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
set_option autoImplicit false
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Expansion
variable (h : d.Expansion)

def upto (m : ℤ) : Finset d.Λ := (h.finite_height m).toFinset

@[simp] theorem mem_upto {m : ℤ} {i : d.Λ} : i ∈ h.upto m ↔ d.height i.val ≤ m :=
  Set.Finite.mem_toFinset _

theorem sum_upto (m : ℤ) {M : Type} [AddCommMonoid M] (f : d.Λ → M) :
    ∑ i ∈ h.upto m, f i = ∑ i ∈ h.upto (m-1), f i + ∑ i ∈ h.row m, f i := by
  classical
  have hd : Disjoint (h.upto (m-1)) (h.row m) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    rw [mem_upto] at hi
    rw [mem_row] at hj
    omega
  rw [← Finset.sum_union hd]
  congr 1
  ext
  rw [Finset.mem_union, mem_upto, mem_upto, mem_row]
  omega

theorem upto_neg {m : ℤ} (hm : m < 0) : h.upto m = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi => hm.not_ge
    ((d.height_nonneg i).trans (h.mem_upto.mp hi))

end Expansion

variable [Infinite K]
def FiniteSections (d : F.Data) : Prop :=
  ∀ i : d.Λ, Module.Finite K (d.nabla i.val)

namespace Expansion
/-- The predicted cumulative dimension, summed on the actual lattice. -/
def size (h : d.Expansion) (m : ℤ) : ℕ :=
  ∑ i ∈ h.upto m, Module.finrank K (d.nabla i.val)
end Expansion

namespace Peaks
variable {X : G.AlgebraAction B} {e : B →ₐ[K] K} (p : d.Peaks X e)
  (fin : d.FiniteSections)

def LowerBound : Prop := ∀ m : ℤ, p.expansion.size m ≤ Module.finrank K (d.W X.rep m)

def kerInclusion (m : ℤ) : (p.rows m).ker →ₗ[K] d.W X.rep (m-1) :=
  (((d.W X.rep m).subtype).comp (p.rows m).ker.subtype).codRestrict _ fun x =>
    (p.rows_zero m x.val).mp x.property

theorem kerInclusion_injective (m : ℤ) : Function.Injective (p.kerInclusion m) :=
  fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : d.W X.rep (m-1) => z.val) he))

include fin in
theorem row_finite (m : ℤ) : Module.Finite K (p.Row m) := by
  let : ∀ i : p.expansion.row m, Module.Finite K (d.nabla i.val.val) := fun i => fin i.val
  exact Module.Finite.pi

include fin in
theorem size_step (m : ℤ) :
    p.expansion.size m = p.expansion.size (m-1) + Module.finrank K (p.Row m) := by
  let : ∀ i : p.expansion.row m, Module.Finite K (d.nabla i.val.val) := fun i => fin i.val
  unfold Expansion.size Row
  rw [Module.finrank_pi_fintype, p.expansion.sum_upto]
  exact congrArg (_ + ·) (Finset.sum_attach _ (fun i : d.Λ => Module.finrank K (d.nabla i.val))).symm

include fin in
theorem estimate (m : ℤ) :
    Module.Finite K (d.W X.rep m) ∧ Module.finrank K (d.W X.rep m) ≤ p.expansion.size m := by
  suffices h : ∀ n : ℕ, ∀ j : ℤ, j < n →
      Module.Finite K (d.W X.rep j) ∧ Module.finrank K (d.W X.rep j) ≤ p.expansion.size j from
    h (m.toNat+1) m (by omega)
  intro n
  induction n with
  | zero =>
    intro j hj
    rw [p.W_neg (m := j) (by omega)]
    exact ⟨inferInstance, by simp⟩
  | succ n ih =>
    intro j hj
    obtain ⟨hf,hle⟩ := ih (j-1) (by omega)
    let := p.row_finite fin j
    obtain ⟨hf',hle'⟩ := Symbol.rank_from_kernel (p.rows j) (p.kerInclusion j)
      (p.kerInclusion_injective j)
    rw [p.size_step fin j]
    exact ⟨hf',hle'.trans (Nat.add_le_add_right hle _)⟩

include fin in
theorem full_of_lower (lo : p.LowerBound) : p.Full := by
  intro m
  let := p.row_finite fin m
  let := (p.estimate fin m).1
  obtain ⟨hf,hb⟩ := p.estimate fin (m-1)
  have hk := LinearMap.finrank_le_finrank_of_injective (p.kerInclusion_injective m)
  have he := (p.rows m).finrank_range_add_finrank_ker
  have hl := lo m
  rw [p.size_step fin m] at hl
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (p.rows m).range.finrank_le
  omega

include fin in
theorem sharp (lo : p.LowerBound) (m : ℤ) :
    Module.finrank K (d.W X.rep m) = p.expansion.size m :=
  le_antisymm (p.estimate fin m).2 (lo m)

end Peaks
end
end CharTwo.AffineGroup.Flag.Data
