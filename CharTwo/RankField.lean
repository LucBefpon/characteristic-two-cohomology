import CharTwo.RankMinor
import CharTwo.BarJacobsonClear

/-!
# Testing field derivations on regular elements

Square denominators are common constants. Hence any linear combination
of the extended derivations is determined by its values on the original
domain. This provides the separating row evaluations for the minor test.
-/
namespace CharTwo.Rank
open Jacobson
noncomputable section
set_option autoImplicit false

theorem finite_span_range {K V F W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [Module.Finite K V] [Field F] [Algebra K F]
    [AddCommGroup W] [Module K W] [Module F W] [IsScalarTower K F W] (f : V →ₗ[K] W) :
    Module.Finite F (Submodule.span F (Set.range f)) := by
  obtain ⟨S,hS,h⟩ := Submodule.fg_def.mp (Module.Finite.iff_fg.mp
    (inferInstance : Module.Finite K (LinearMap.range f)))
  have eq : Set.range f = ↑(Submodule.span K S) := by rw [h]; rfl
  rw [eq,Submodule.span_span_of_tower]
  exact Module.Finite.span_of_finite F hS

variable {R F ι : Type*} [CommRing R] [Field F] [Algebra R F] (δ : ι → F →+ F)

def column (i : ι) : operators δ := ⟨δ i,generator_mem δ i⟩

theorem columns_span : Submodule.span F (Set.range (column δ)) = ⊤ := by
  apply top_unique
  rintro ⟨x,hx⟩ htop
  clear htop
  change x ∈ Submodule.span F (Set.range δ) at hx
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact Submodule.subset_span (Set.mem_range_self i)
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

def row (x : R) : Module.Dual F (operators δ) :=
  evaluation (operators δ) (algebraMap R F x)

variable [IsDomain R] [IsFractionRing R F] {D : ι → R →+ R} (h : ∀ i, Scales (D i) (δ i))

include h in
theorem rows_separate (d : operators δ) (hd : ∀ x : R, row δ x d = 0) : d = 0 := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro z
  obtain ⟨a,s,hs,hz⟩ := clear_square R z
  have eq : d.val z * algebraMap R F (s^2) = d.val (algebraMap R F a) := by
    have p := d.property
    generalize d.val = u at *
    induction p using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,rfl⟩ := hx
      exact (h i z a s hz).trans ((h i).apply_map a).symm
    | zero => simp
    | add x y _ _ hx hy => rw [AddMonoidHom.add_apply,add_mul,hx,hy,AddMonoidHom.add_apply]
    | smul c x _ hx =>
      rw [AddMonoidHom.smul_apply,AddMonoidHom.smul_apply,smul_eq_mul,smul_eq_mul,mul_assoc,hx]
  apply mul_right_cancel₀ (denominator_ne_zero F hs)
  rw [eq,show d.val (algebraMap R F a) = 0 from hd a]
  exact (zero_mul _).symm

variable [Module.Finite F (operators δ)]

include h in
theorem field_minor :
    Minor (fun i a => algebraMap R F (D i a)) (Module.finrank F (operators δ)) := by
  have eq : (fun i a => algebraMap R F (D i a)) =
      (fun i (a : R) => row δ a (column δ i)) :=
    funext fun i => funext fun a => ((h i).apply_map a).symm
  rw [eq]
  exact minor_finrank (column δ) (row δ (R := R)) (columns_span δ) (rows_separate δ h)

omit [IsDomain R] [IsFractionRing R F] in
include h in
theorem field_minor_le {n : ℕ} (hn : Minor (fun i a => algebraMap R F (D i a)) n) :
    n ≤ Module.finrank F (operators δ) := by
  apply minor_le (column δ) (row δ (R := R))
  have eq : (fun i (a : R) => row δ a (column δ i)) =
      (fun i a => algebraMap R F (D i a)) :=
    funext fun i => funext fun a => (h i).apply_map a
  rwa [eq]

end
end CharTwo.Rank
