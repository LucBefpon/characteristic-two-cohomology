import CharTwo.Finite
import CharTwo.SymbolScalars

/-!
# Evaluation of Tate classes on the reduced fixed scheme

For inversion on an affine group this scheme is the reduced scheme of
involutions, including the identity. Everything below holds for any affine
scheme with an involution over a field of characteristic two.
-/
namespace CharTwo.Inversion
open Frontier.Tate CharTwo.Symbol
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] (s : A →ₐ[K] A)

def fixed : Subalgebra K A where
  toSubsemiring := (fixedRing s.toRingHom).toSubsemiring
  algebraMap_mem' := s.commutes

def fixedIncl : fixedRing s.toRingHom →ₐ[K] A where
  toRingHom := (fixedRing s.toRingHom).subtype
  commutes' _ := rfl

/-- The equalizer subscheme is defined by all differences, here also sums. -/
def equations : Ideal A := Ideal.span (Set.range fun a => a - s a)

abbrev Locus := A ⧸ (equations s).radical

theorem locus_reduced : IsReduced (Locus s) := reduced_quotient _

def restrict : A →ₐ[K] Locus s := Ideal.Quotient.mkₐ K (equations s).radical

theorem restrict_surjective : Function.Surjective (restrict s) :=
  Ideal.Quotient.mkₐ_surjective K _

theorem restrict_eq_zero {x : A} :
    restrict s x = 0 ↔ ∃ n : ℕ, x ^ n ∈ equations s := Ideal.Quotient.eq_zero_iff_mem

@[simp] theorem restrict_apply (x : A) : restrict s (s x) = restrict s x := by
  symm
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.subset_span ⟨x, rfl⟩))

variable [CharP K 2]

def eval : Tate s.toRingHom →ₐ[K] Locus s :=
  Ideal.Quotient.liftₐ (normIdeal s.toRingHom) ((restrict s).comp (fixedIncl s)) <| by
    rintro x ⟨a, ha⟩
    change restrict s x.val = 0
    rw [← ha]
    change restrict s (a + s a) = 0
    rw [map_add, restrict_apply, twice K]

@[simp] theorem eval_cls (z : fixedRing s.toRingHom) :
    eval s (cls s.toRingHom z) = restrict s z.val := rfl

variable (hs : Function.Involutive s)

include hs in
theorem eval_norm (a : A) :
    eval s (normMap s.toRingHom hs a) = (restrict s a) ^ 2 := by
  change restrict s (a * s a) = _
  rw [map_mul, restrict_apply, pow_two]

include hs in
theorem square_in_range (b : Locus s) : ∃ x, eval s x = b ^ 2 := by
  obtain ⟨a, rfl⟩ := restrict_surjective s b
  exact ⟨_, eval_norm s hs a⟩

omit [CharP K 2] in
theorem norm_invariant (a : A) :
    normMap s.toRingHom hs (s a) = normMap s.toRingHom hs a := by
  apply congrArg (cls s.toRingHom)
  apply Subtype.ext
  change s a * s (s a) = a * s a
  rw [hs a, mul_comm]

omit [CharP K 2] in
theorem equations_le_ker_norm :
    equations s ≤ RingHom.ker (normMap s.toRingHom hs) := by
  apply Ideal.span_le.mpr
  rintro x ⟨a, rfl⟩
  change normMap s.toRingHom hs (a - s a) = 0
  rw [map_sub, norm_invariant, sub_self]

include hs in
theorem eval_eq_zero_iff (x : Tate s.toRingHom) : eval s x = 0 ↔ IsNilpotent x := by
  let := locus_reduced s
  refine ⟨?_, fun h => (IsNilpotent.map h (eval s)).eq_zero⟩
  obtain ⟨a, rfl⟩ := cls_surjective _ x
  rw [eval_cls, restrict_eq_zero]
  rintro ⟨n, hn⟩
  have h : normMap s.toRingHom hs (a.val ^ n) = 0 := equations_le_ker_norm s hs hn
  rw [map_pow, norm_fixed_square] at h
  exact ⟨2 * n, by rw [pow_mul]; exact h⟩

include hs in
theorem ker_eval : RingHom.ker (eval s) = nilradical (Tate s.toRingHom) := by
  ext x
  exact (eval_eq_zero_iff s hs x).trans mem_nilradical.symm

include hs in
theorem eval_injective_iff : Function.Injective (eval s) ↔ IsReduced (Tate s.toRingHom) := by
  constructor
  · intro h
    exact ⟨fun x hx => (injective_iff_map_eq_zero _).mp h x ((eval_eq_zero_iff s hs x).mpr hx)⟩
  · intro h
    exact (injective_iff_map_eq_zero _).mpr fun x hx => ((eval_eq_zero_iff s hs x).mp hx).eq_zero

variable [Algebra.FiniteType K A]

include hs in
omit [CharP K 2] in
theorem fixed_finiteType : Algebra.FiniteType K (fixedRing s.toRingHom) := by
  have h : Algebra.FiniteType K (fixed s) := by
    apply finiteType_of_pairs _ s
    · intro x
      change s (x + s x) = x + s x
      rw [map_add, hs x, add_comm]
    · intro x
      change s (x * s x) = x * s x
      rw [map_mul, hs x, mul_comm]
  let j : fixed s →ₐ[K] fixedRing s.toRingHom := {
    toFun := fun x => ⟨x.val, x.property⟩
    map_zero' := rfl
    map_one' := rfl
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl
    commutes' := fun _ => rfl }
  exact Algebra.FiniteType.of_surjective j fun x => ⟨⟨x.val, x.property⟩, rfl⟩

include hs in
omit [CharP K 2] in
theorem tate_finiteType : Algebra.FiniteType K (Tate s.toRingHom) := by
  let := fixed_finiteType s hs
  exact Algebra.FiniteType.of_surjective (clsAlg K s.toRingHom) (cls_surjective _)

include hs in
theorem eval_finite : RingHom.Finite (eval s).toRingHom := by
  let := (eval s).toRingHom.toAlgebra
  let : IsScalarTower K (Tate s.toRingHom) (Locus s) :=
    IsScalarTower.of_algebraMap_eq fun c => ((eval s).commutes c).symm
  let : Algebra.FiniteType K (Locus s) :=
    Algebra.FiniteType.of_surjective _ (restrict_surjective s)
  let : Algebra.FiniteType (Tate s.toRingHom) (Locus s) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  have : Algebra.IsIntegral (Tate s.toRingHom) (Locus s) := by
    constructor
    intro x
    obtain ⟨y, hy⟩ := square_in_range s hs x
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    rw [← hy]
    exact isIntegral_algebraMap (x := y)
  exact Algebra.IsIntegral.finite
end
end CharTwo.Inversion
