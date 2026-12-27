import PhaseTwo.MultiplicityLocalJets
import PhaseTwo.MultiplicityEqual
import CharTwo.SymbolNaturality
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-!
# Étale comparison of tangent rings and Hilbert–Samuel functions
-/
namespace PhaseTwo.Multiplicity
open CharTwo CharTwo.Symbol Module
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K R B : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B]

variable {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}

abbrev Reduced (A : Type) [CommRing A] := A ⧸ nilradical A

abbrev reducedAt (x : R →ₐ[K] K) := Reduced (Tangent (RingHom.ker x))

def reductionCongr (e : R ≃ₐ[K] B) : Reduced R ≃ₐ[K] Reduced B :=
  Ideal.quotientEquivAlg _ _ e (by
    ext b
    rw [Ideal.mem_map_iff_of_surjective (e : R →+* B) e.surjective,mem_nilradical]
    constructor
    · intro h
      exact ⟨e.symm b,mem_nilradical.mpr (h.map e.symm),e.apply_symm_apply b⟩
    rintro ⟨a,ha,rfl⟩
    exact (mem_nilradical.mp ha).map e)

def gradedArrow (h : y.comp f = x) :
    Tangent (RingHom.ker x) →ₐ[K] Tangent (RingHom.ker y) :=
  mapGrAlg f fun n _ ha => preserves_power h n ha

theorem gradedArrow_term (h : y.comp f = x) {q : ℕ} {a : R}
    (ha : a ∈ adic (RingHom.ker x) q) :
    gradedArrow h (term (adic (RingHom.ker x)) q a ha) =
      term (adic (RingHom.ker y)) q (f a) (preserves_power h q ha) :=
  mapGrAlg_term f (W := adic (RingHom.ker x)) (V := adic (RingHom.ker y))
    (fun n _ hb => preserves_power h n hb) ha

theorem gradedArrow_proj (h : y.comp f = x) (q : ℕ) (z : Tangent (RingHom.ker x)) :
    gradedArrow h (proj _ q z) = proj _ q (gradedArrow h z) := by
  induction z using gr_induction _ with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | hom i a ha =>
    rw [gradedArrow_term,proj_term,proj_term]
    split
    · rw [gradedArrow_term]
    rw [map_zero]

theorem JetAt.graded_injective (h : JetAt f y) :
    Function.Injective (gradedArrow (f := f) (y := y) rfl) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  apply gr_ext_zero
  intro q
  have hx := gradedArrow_proj (f := f) (y := y) rfl q z
  rw [hz,map_zero] at hx
  obtain ⟨a,ha,he⟩ := mem_piece.mp (project_piece (K := K) q z)
  rw [← he,gradedArrow_term,term_eq_zero_iff] at hx
  rw [← he,term_eq_zero_iff]
  exact (h.power_iff (q+1) a).mp hx

theorem JetAt.graded_surjective (h : JetAt f y) :
    Function.Surjective (gradedArrow (f := f) (y := y) rfl) := by
  let g := gradedArrow (f := f) (y := y) rfl
  intro z
  induction z using gr_induction _ with
  | zero => exact ⟨0,map_zero g⟩
  | add a b ha hb =>
    obtain ⟨u,rfl⟩ := ha
    obtain ⟨v,rfl⟩ := hb
    exact ⟨u+v,map_add g u v⟩
  | hom q b hb =>
    obtain ⟨a,ha⟩ := h.approximate q b
    have hx : a ∈ adic (RingHom.ker (y.comp f)) q := by
      apply (h.power_iff _ _).mp
      have ht := ((RingHom.ker y)^q).add_mem (Ideal.pow_le_pow_right q.le_succ ha) hb
      rwa [sub_add_cancel] at ht
    refine ⟨term _ q a hx,?_⟩
    rw [gradedArrow_term,term_eq_iff]
    exact ha

def JetAt.gradedEquiv (h : JetAt f y) :
    Tangent (RingHom.ker (y.comp f)) ≃ₐ[K] Tangent (RingHom.ker y) :=
  AlgEquiv.ofBijective _ ⟨h.graded_injective,h.graded_surjective⟩

def JetAt.reducedEquiv (h : JetAt f y) :
    reducedAt (y.comp f) ≃ₐ[K] reducedAt y := reductionCongr h.gradedEquiv

theorem JetAt.hilbert (h : JetAt f y) :
    hilbertSamuel K (RingHom.ker (y.comp f)) = hilbertSamuel K (RingHom.ker y) := by
  funext q
  cases q with
  | zero => rw [hilbert_zero,hilbert_zero]
  | succ q =>
    obtain ⟨e,_⟩ := h.jets q
    exact congrArg Int.ofNat e.toLinearEquiv.finrank_eq

end
end PhaseTwo.Multiplicity
