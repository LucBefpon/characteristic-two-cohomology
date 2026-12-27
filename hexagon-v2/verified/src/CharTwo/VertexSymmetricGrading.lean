import CharTwo.VertexSymmetricBase

/-!
# Intrinsic cochain grading

The product subspaces give an internal direct sum. Their projections are
coefficients in scaling by one indeterminate. Consequently homogeneity is
equivalent to the scaling law over all test algebras, without requiring
an infinite coefficient field.
-/

namespace CharTwo.SymmetricModel
open Polynomial
noncomputable section
set_option autoImplicit false

variable {K M R S : Type} [CommRing K] [AddCommGroup M] [Module K M]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    (U : SymmetricModel K M R)

theorem linear_injective [Module.Free K M] : Function.Injective U.linear := by
  intro x y h
  let b := Module.Free.chooseBasis K M
  apply b.ext_elem
  intro i
  have he := congrArg (U.lift (b.coord i)) h
  rw [lift_linear, lift_linear] at he
  exact he

def linearEquiv [Module.Free K M] : M ≃ₗ[K] U.part 1 :=
  LinearEquiv.ofBijective (U.linear.codRestrict (U.part 1) U.linear_mem) (by
    refine ⟨fun _ _ h => U.linear_injective (congrArg Subtype.val h), ?_⟩
    intro x
    have h : x.val ∈ LinearMap.range U.linear :=
      (congrArg (fun P : Submodule K R => x.val ∈ P) U.part_one).mp x.property
    obtain ⟨m,hm⟩ := h
    exact ⟨m,Subtype.ext hm⟩)

theorem linearEquiv_apply [Module.Free K M] (m : M) :
    (U.linearEquiv m).val = U.linear m := rfl

theorem scalar_mem (c : K) : algebraMap K R c ∈ U.part 0 := by
  rw [part, pow_zero]
  exact Submodule.mem_one.mpr ⟨c,rfl⟩

theorem part_exhaustive : (⨆ q, U.part q) = ⊤ := by
  let P := ⨆ q, U.part q
  apply top_unique
  intro x _
  apply U.induction (p := fun y => y ∈ P) x
  · exact fun m => (le_iSup U.part 1) (U.linear_mem m)
  · exact fun c => (le_iSup U.part 0) (U.scalar_mem c)
  · exact fun _ _ => P.add_mem
  · intro a b ha hb
    refine Submodule.iSup_induction U.part (motive := fun y => y * b ∈ P) ha ?_
      (by rw [zero_mul]; exact P.zero_mem)
      (fun x y hx hy => by rw [add_mul]; exact P.add_mem hx hy)
    intro q y hy
    refine Submodule.iSup_induction U.part (motive := fun z => y * z ∈ P) hb ?_
      (by rw [mul_zero]; exact P.zero_mem)
      (fun x z hx hz => by rw [mul_add]; exact P.add_mem hx hz)
    exact fun p _ hz => (le_iSup U.part (q+p)) (U.mul_mem hy hz)

theorem part_induction {p : R → Prop} (x : R)
    (hom : ∀ q, ∀ y ∈ U.part q, p y) (add : ∀ y z, p y → p z → p (y+z)) : p x :=
  Submodule.iSup_induction U.part (motive := p) (show x ∈ ⨆ q, U.part q from by
    rw [part_exhaustive]; trivial) hom (hom 0 0 (U.part 0).zero_mem) add

/-- Evaluate a polynomial after multiplying the input vector by `c`. -/
def scale (p : R →ₐ[K] S) (c : S) : R →ₐ[K] S :=
  U.lift (c • (p.toLinearMap.comp U.linear))

theorem scale_linear (p : R →ₐ[K] S) (c : S) (m : M) :
    U.scale p c (U.linear m) = c * p (U.linear m) :=
  U.lift_linear _ _

theorem scale_part (p : R →ₐ[K] S) (c : S) {q : ℕ} {x : R} (hx : x ∈ U.part q) :
    U.scale p c x = c ^ q * p x := by
  induction q generalizing x with
  | zero =>
    rw [part, pow_zero] at hx
    obtain ⟨k,rfl⟩ := Submodule.mem_one.mp hx
    rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]
  | succ q ih =>
    rw [U.part_add, U.part_one] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · rintro y hy _ ⟨m,rfl⟩
      rw [map_mul, ih hy, scale_linear, pow_succ, map_mul, mul_mul_mul_comm]
    · intro y z hy hz
      rw [map_add, map_add, hy, hz, mul_add]

/-- The coefficient of the homogeneous term of degree `q`. -/
def component (q : ℕ) : Module.End K R where
  toFun x := (U.scale CAlgHom X x).coeff q
  map_add' x y := by rw [map_add,coeff_add]
  map_smul' c x := by rw [map_smul, Algebra.smul_def, Polynomial.algebraMap_apply, coeff_C_mul,
    Algebra.smul_def]; rfl

theorem component_part (q : ℕ) {j : ℕ} {x : R} (hx : x ∈ U.part j) :
    U.component q x = if q = j then x else 0 := by
  change (U.scale CAlgHom X x).coeff q = _
  rw [scale_part _ _ _ hx, CAlgHom_apply, mul_comm, coeff_C_mul_X_pow]

theorem component_self {q : ℕ} {x : R} (hx : x ∈ U.part q) : U.component q x = x :=
  (U.component_part q hx).trans (ite_eq_left rfl)

theorem component_mem (q : ℕ) (x : R) : U.component q x ∈ U.part q := by
  apply U.part_induction (p := fun y => U.component q y ∈ U.part q) x
  · intro j y hy
    rw [component_part _ _ hy]
    split
    · next h => exact h.symm ▸ hy
    · exact (U.part q).zero_mem
  · intro y z hy hz
    rw [map_add]
    exact (U.part q).add_mem hy hz

theorem part_iff_scaling {q : ℕ} {x : R} :
    x ∈ U.part q ↔ ∀ (S : Type) [CommRing S] [Algebra K S] (p : R →ₐ[K] S) (c : S),
      U.scale p c x = c ^ q * p x := by
  refine ⟨fun h _ _ _ p c => U.scale_part p c h, fun h => ?_⟩
  have he : U.component q x = x := by
    change (U.scale CAlgHom X x).coeff q = _
    rw [h, CAlgHom_apply, mul_comm, coeff_C_mul_X_pow, ite_eq_left rfl]
  exact he ▸ U.component_mem q x

theorem part_independent : iSupIndep U.part := by
  rw [iSupIndep_def]
  intro i
  have hle : (⨆ j, ⨆ (_ : j ≠ i), U.part j) ≤ LinearMap.ker (U.component i) := by
    refine iSup_le fun j => iSup_le fun h x hx => LinearMap.mem_ker.mpr ?_
    rw [component_part _ _ hx, ite_eq_right h.symm]
  exact Submodule.disjoint_def.mpr fun x hx hx' =>
    (U.component_self hx).symm.trans (LinearMap.mem_ker.mp (hle hx'))

theorem part_internal : DirectSum.IsInternal U.part :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top U.part_independent U.part_exhaustive

@[instance_reducible] def grading : GradedAlgebra U.part where
  one_mem := by simpa only [map_one] using U.scalar_mem 1
  mul_mem := fun _ _ _ _ hx hy => U.mul_mem hx hy
  toDecomposition := DirectSum.IsInternal.chooseDecomposition _ U.part_internal

/-- Every internal algebra grading assigning degree one to the generators
has exactly these homogeneous subspaces. -/
theorem part_unique (P : ℕ → Submodule K R) [GradedAlgebra P]
    (h : ∀ m, U.linear m ∈ P 1) : P = U.part := by
  have hle : ∀ q, U.part q ≤ P q := by
    intro q
    induction q with
    | zero =>
      rw [part, pow_zero]
      exact Submodule.one_le.mpr (SetLike.GradedOne.one_mem (A := P))
    | succ n ih =>
      rw [part_add,part_one]
      apply Submodule.mul_le.mpr
      rintro x hx _ ⟨m,rfl⟩
      exact SetLike.GradedMul.mul_mem (ih hx) (h m)
  funext q
  refine le_antisymm ?_ (hle q)
  intro x hx
  let B := ⨆ j, ⨆ (_ : j ≠ q), P j
  have hB : x - U.component q x ∈ B := by
    apply U.part_induction (p := fun y => y - U.component q y ∈ B) x
    · intro j y hy
      rw [component_part _ _ hy]
      by_cases hj : q = j
      · rw [ite_eq_left hj, sub_self]
        exact B.zero_mem
      rw [ite_eq_right hj, sub_zero]
      have h₂ : P j ≤ ⨆ (_ : j ≠ q), P j :=
        le_iSup (fun _ : j ≠ q => P j) (Ne.symm hj)
      exact (h₂.trans (le_iSup (fun i => ⨆ (_ : i ≠ q), P i) j)) (hle j hy)
    · intro y z hy hz
      rw [map_add, add_sub_add_comm]
      exact B.add_mem hy hz
  have hd : Disjoint (P q) B :=
    iSupIndep_def.mp (DirectSum.Decomposition.isInternal P).submodule_iSupIndep q
  have e := sub_eq_zero.mp (Submodule.disjoint_def.mp hd _
    ((P q).sub_mem hx (hle q (U.component_mem _ _))) hB)
  exact e.symm ▸ U.component_mem q x

end
end CharTwo.SymmetricModel
