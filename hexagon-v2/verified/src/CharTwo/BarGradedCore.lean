import Mathlib.Algebra.DirectSum.Algebra

/-!
# An external direct sum of homogeneous pieces

A family of linear embeddings with additive coefficient projectors and spanning image
determines a graded algebra if the images multiply in the indicated degrees. The
multiplication here uses Mathlib's graded monoid and direct sum, so the underlying
addition, scalar action and finitely supported coordinates are the usual ones.
-/

noncomputable section

open scoped DirectSum

namespace CharTwo

variable {ι : Type} [AddCommMonoid ι] (K B : Type) [Field K] [CommRing B] [Algebra K B]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]

structure ExternalPieces where
  inc : ∀ i, V i →ₗ[K] B
  inj : ∀ i, Function.Injective (inc i)
  proj : ι → B →+ B
  proj_same : ∀ i x, proj i (inc i x) = inc i x
  proj_other : ∀ {i j}, i ≠ j → ∀ x, proj i (inc j x) = 0
  unit_mem : ∃ e, inc 0 e = 1
  mul_mem : ∀ {i j} (x : V i) (y : V j), ∃ z, inc (i + j) z = inc i x * inc j y
  span : ∀ (P : B → Prop), P 0 → (∀ b c, P b → P c → P (b + c)) →
    (∀ i x, P (inc i x)) → ∀ b, P b

namespace ExternalPieces

variable {K B V} (E : ExternalPieces K B V)

def unit : V 0 := E.unit_mem.choose

def prod {i j} (x : V i) (y : V j) : V (i + j) := (E.mul_mem x y).choose

theorem inc_unit : E.inc 0 E.unit = 1 := E.unit_mem.choose_spec

theorem inc_prod {i j} (x : V i) (y : V j) :
    E.inc (i + j) (E.prod x y) = E.inc i x * E.inc j y :=
  (E.mul_mem x y).choose_spec

theorem homogeneous_ext {x y : GradedMonoid V} (hi : x.fst = y.fst)
    (hv : E.inc x.fst x.snd = E.inc y.fst y.snd) : x = y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  change i = j at hi
  subst j
  exact congrArg (GradedMonoid.mk i) (E.inj i hv)

@[instance_reducible]
def gradedRing : DirectSum.GCommRing V where
  mul := E.prod
  mul_zero := by
    intro i j x
    apply E.inj
    change E.inc (i+j) (E.prod x 0) = _
    rw [E.inc_prod, map_zero, mul_zero, map_zero]
  zero_mul := by
    intro i j y
    apply E.inj
    change E.inc (i+j) (E.prod 0 y) = _
    rw [E.inc_prod, map_zero, zero_mul, map_zero]
  mul_add := by
    intro i j x y z
    apply E.inj
    change E.inc (i+j) (E.prod x (y+z)) = E.inc _ (E.prod x y + E.prod x z)
    rw [E.inc_prod, map_add, mul_add, map_add, E.inc_prod, E.inc_prod]
  add_mul := by
    intro i j x y z
    apply E.inj
    change E.inc (i+j) (E.prod (x+y) z) = E.inc _ (E.prod x z + E.prod y z)
    rw [E.inc_prod, map_add, add_mul, map_add, E.inc_prod, E.inc_prod]
  one := E.unit
  one_mul := by
    rintro ⟨i,x⟩
    apply E.homogeneous_ext (zero_add i)
    change E.inc (0+i) (E.prod E.unit x) = E.inc i x
    rw [E.inc_prod, E.inc_unit, one_mul]
  mul_one := by
    rintro ⟨i,x⟩
    apply E.homogeneous_ext (add_zero i)
    change E.inc (i+0) (E.prod x E.unit) = E.inc i x
    rw [E.inc_prod, E.inc_unit, mul_one]
  mul_assoc := by
    rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩
    apply E.homogeneous_ext (add_assoc i j k)
    change E.inc _ (E.prod (E.prod x y) z) = E.inc _ (E.prod x (E.prod y z))
    simp only [E.inc_prod, mul_assoc]
  gnpow_zero' := @GradedMonoid.GMonoid.gnpowRec_zero ι V _ ⟨E.prod⟩ ⟨E.unit⟩
  gnpow_succ' := @GradedMonoid.GMonoid.gnpowRec_succ ι V _ ⟨E.prod⟩ ⟨E.unit⟩
  natCast n := n • E.unit
  natCast_zero := zero_smul ℕ _
  natCast_succ n := by
    rw [add_smul, one_smul]
  intCast n := n • E.unit
  intCast_ofNat n := natCast_zsmul _ _
  intCast_negSucc_ofNat n := negSucc_zsmul _ _
  mul_comm := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    apply E.homogeneous_ext (add_comm i j)
    change E.inc _ (E.prod x y) = E.inc _ (E.prod y x)
    rw [E.inc_prod, E.inc_prod, mul_comm]

@[instance_reducible]
def gradedAlgebra : letI := E.gradedRing
    DirectSum.GAlgebra K V :=
  letI := E.gradedRing
  { toFun := { toFun := fun r => r • E.unit
               map_zero' := zero_smul K _
               map_add' := fun r s => add_smul r s E.unit }
    map_one := one_smul K _
    map_mul := by
      intro r s
      apply E.homogeneous_ext (zero_add 0).symm
      change E.inc 0 ((r*s) • E.unit) = E.inc _ (E.prod (r • E.unit) (s • E.unit))
      simp only [E.inc_prod, map_smul, E.inc_unit, Algebra.smul_def, mul_one, map_mul]
    commutes := fun _ _ => GradedMonoid.GCommMonoid.mul_comm _ _
    smul_def := by
      rintro r ⟨i,x⟩
      apply E.homogeneous_ext (zero_add i).symm
      change E.inc i (r • x) = E.inc _ (E.prod (r • E.unit) x)
      rw [map_smul, E.inc_prod, map_smul, E.inc_unit, smul_mul_assoc, one_mul] }

variable [DecidableEq ι]

def combine : (⨁ i, V i) →ₗ[K] B := DirectSum.toModule K ι B E.inc

theorem combine_of (i : ι) (x : V i) :
    E.combine (DirectSum.of V i x) = E.inc i x :=
  DirectSum.toModule_lof K i x

theorem project_combine (i : ι) (x : ⨁ i, V i) :
    E.proj i (E.combine x) = E.inc i (DirectSum.component K ι V i x) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | of j y =>
    rw [E.combine_of, ← DirectSum.lof_eq_of K, DirectSum.component.of]
    by_cases h : j = i
    · subst j
      rw [E.proj_same]
      simp
    · rw [E.proj_other (Ne.symm h), dite_eq_right h, map_zero]

theorem combine_bijective : Function.Bijective E.combine := by
  constructor
  · intro x y h
    apply DirectSum.ext
    intro i
    have eq := congrArg (E.proj i) h
    rw [E.project_combine, E.project_combine] at eq
    exact E.inj i eq
  · intro b
    refine E.span (fun b => ∃ x, E.combine x = b) ⟨0, map_zero _⟩ ?_ ?_ b
    · rintro b c ⟨x,rfl⟩ ⟨y,rfl⟩
      exact ⟨x+y, map_add _ _ _⟩
    · exact fun i x => ⟨_, E.combine_of i x⟩

def equiv : letI := E.gradedRing
    letI := E.gradedAlgebra
    (⨁ i, V i) ≃ₐ[K] B :=
  letI := E.gradedRing
  letI := E.gradedAlgebra
  AlgEquiv.ofBijective (DirectSum.toAlgebra K V E.inc E.inc_unit E.inc_prod)
    E.combine_bijective

theorem equiv_of (i : ι) (x : V i) : letI := E.gradedRing
    letI := E.gradedAlgebra
    E.equiv (DirectSum.of V i x) = E.inc i x :=
  E.combine_of i x

theorem equiv_component (i : ι) (x : ⨁ i, V i) : letI := E.gradedRing
    letI := E.gradedAlgebra
    E.proj i (E.equiv x) = E.inc i (DirectSum.component K ι V i x) :=
  E.project_combine i x

theorem equiv_range (i : ι) (x : ⨁ i, V i) : letI := E.gradedRing
    letI := E.gradedAlgebra
    E.equiv x ∈ LinearMap.range (E.inc i) ↔
      x ∈ LinearMap.range (DirectSum.lof K ι V i) := by
  let _ := E.gradedRing
  let _ := E.gradedAlgebra
  constructor
  · rintro ⟨y,h⟩
    exact ⟨y, E.equiv.injective ((E.equiv_of i y).trans h)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y, (E.equiv_of i y).symm⟩

end ExternalPieces

end CharTwo
