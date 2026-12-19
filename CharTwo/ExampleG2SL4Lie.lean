import CharTwo.ExampleG2SL4SL4Roots
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Restricted Lie algebras `sl₄`, `psl₄`, and `g₂` in characteristic two

We formalize the restricted Lie algebra side of Example 10.6 (`degrees.tex`, `ex:change-type`):
1. General characteristic-two restricted Lie algebras (`RestrictedLie`), homomorphisms,
   equivalences, central toral quotients, unique square-zero lifts over algebraically closed
   fields, and automatic restrictedness for surjective Lie homomorphisms into zero-center targets.
2. Instantiation on any `AffineGroup` Lie algebra (`restrictedLieOfGroup`) and on `SL4.sl4 K`,
   with the restricted Lie isomorphism `(SL4.group K).lie ≃ sl4 K`.
3. The 14-dimensional quotient `psl4 K := sl4 K ⧸ K · I₄`, its linear section `secPsl4`, and
   its trivial center (`psl4_center_zero`).
4. The 14-dimensional Chevalley restricted Lie algebra `g2Lie K` built directly from the root
   system `DegreeTable.typeG2`, and the explicit restricted Lie algebra isomorphism
   `g2LieIso : g2Lie K ≃ psl4 K` matching `change_type.py`.
5. The shared cascade element `X = E₃₀ + E₂₁` with `X² = 0`, `[X, E₀₃ + E₁₂] = I₄`, and
   adjoint ranks `7` on `sl4 K` and `6` on `psl4 K`.
-/

namespace CharTwo.G2SL4
noncomputable section
set_option autoImplicit false

theorem module_add_eq_zero {K L : Type} [Field K] [CharP K 2] [AddCommGroup L] [Module K L]
    {x y : L} : x + y = 0 ↔ x = y :=
  ⟨fun h => by
    rw [← add_zero x, ← CharTwo.twice K y, ← add_assoc, h, zero_add],
   fun h => by subst h; exact CharTwo.twice K x⟩

/-! ### General restricted Lie algebras in characteristic two -/

/-- A restricted Lie algebra over a field of characteristic two. -/
structure RestrictedLie (K L : Type) [Field K] [CharP K 2] [AddCommGroup L] [Module K L] where
  bracket : L →ₗ[K] L →ₗ[K] L
  rsq : L → L
  bracket_self : ∀ x, bracket x x = 0
  rsq_smul : ∀ (c : K) (x : L), rsq (c • x) = (c ^ 2) • rsq x
  rsq_add : ∀ x y, rsq (x + y) = rsq x + rsq y + bracket x y
  jacobi : ∀ x y z,
    bracket x (bracket y z) + bracket y (bracket z x) + bracket z (bracket x y) = 0
  ad_rsq : ∀ x y, bracket (rsq x) y = bracket x (bracket x y)

namespace RestrictedLie
variable {K L L₁ L₂ L₃ : Type} [Field K] [CharP K 2]
  [AddCommGroup L] [Module K L]
  [AddCommGroup L₁] [Module K L₁]
  [AddCommGroup L₂] [Module K L₂]
  [AddCommGroup L₃] [Module K L₃]

theorem bracket_comm (RL : RestrictedLie K L) (x y : L) :
    RL.bracket x y = RL.bracket y x := by
  have h := RL.bracket_self (x + y)
  simp only [map_add, LinearMap.add_apply, RL.bracket_self, zero_add, add_zero] at h
  exact (module_add_eq_zero (K := K)).mp h |>.symm

theorem rsq_zero (RL : RestrictedLie K L) : RL.rsq 0 = 0 := by
  have h := RL.rsq_smul 0 0
  simp only [zero_smul, zero_pow (by norm_num : 2 ≠ 0)] at h
  exact h

/-- A restricted Lie algebra has zero center if only `0` commutes with every element. -/
def HasZeroCenter (RL : RestrictedLie K L) : Prop :=
  ∀ x : L, (∀ y : L, RL.bracket x y = 0) → x = 0

/-- A morphism of characteristic-two restricted Lie algebras. -/
structure Hom (RL₁ : RestrictedLie K L₁) (RL₂ : RestrictedLie K L₂) where
  toLinearMap : L₁ →ₗ[K] L₂
  map_bracket' : ∀ x y, toLinearMap (RL₁.bracket x y) = RL₂.bracket (toLinearMap x) (toLinearMap y)
  map_rsq' : ∀ x, toLinearMap (RL₁.rsq x) = RL₂.rsq (toLinearMap x)

instance {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂} :
    FunLike (Hom RL₁ RL₂) L₁ L₂ where
  coe f := f.toLinearMap
  coe_injective f g h := by
    cases f; cases g; congr 1; exact DFunLike.coe_injective h

instance {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂} :
    LinearMapClass (Hom RL₁ RL₂) K L₁ L₂ where
  map_add f := f.toLinearMap.map_add
  map_smulₛₗ f := f.toLinearMap.map_smul

theorem Hom.map_bracket {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (f : Hom RL₁ RL₂) (x y : L₁) :
    f (RL₁.bracket x y) = RL₂.bracket (f x) (f y) := f.map_bracket' x y

theorem Hom.map_rsq {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (f : Hom RL₁ RL₂) (x : L₁) :
    f (RL₁.rsq x) = RL₂.rsq (f x) := f.map_rsq' x

/-- An isomorphism of characteristic-two restricted Lie algebras. -/
structure Equiv (RL₁ : RestrictedLie K L₁) (RL₂ : RestrictedLie K L₂) where
  toLinearEquiv : L₁ ≃ₗ[K] L₂
  map_bracket' : ∀ x y,
    toLinearEquiv (RL₁.bracket x y) = RL₂.bracket (toLinearEquiv x) (toLinearEquiv y)
  map_rsq' : ∀ x, toLinearEquiv (RL₁.rsq x) = RL₂.rsq (toLinearEquiv x)

instance {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂} :
    FunLike (Equiv RL₁ RL₂) L₁ L₂ where
  coe e := e.toLinearEquiv
  coe_injective e₁ e₂ h := by
    cases e₁; cases e₂; congr 1; exact DFunLike.coe_injective h

instance {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂} :
    LinearMapClass (Equiv RL₁ RL₂) K L₁ L₂ where
  map_add e := e.toLinearEquiv.map_add
  map_smulₛₗ e := e.toLinearEquiv.map_smul

theorem Equiv.map_bracket {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) (x y : L₁) :
    e (RL₁.bracket x y) = RL₂.bracket (e x) (e y) := e.map_bracket' x y

theorem Equiv.map_rsq {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) (x : L₁) :
    e (RL₁.rsq x) = RL₂.rsq (e x) := e.map_rsq' x

def Equiv.toHom {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) : Hom RL₁ RL₂ :=
  ⟨e.toLinearEquiv.toLinearMap, e.map_bracket', e.map_rsq'⟩

def Equiv.symm {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) : Equiv RL₂ RL₁ where
  toLinearEquiv := e.toLinearEquiv.symm
  map_bracket' x y := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, e.map_bracket',
      e.toLinearEquiv.apply_symm_apply, e.toLinearEquiv.apply_symm_apply]
  map_rsq' x := by
    apply e.toLinearEquiv.injective
    rw [e.toLinearEquiv.apply_symm_apply, e.map_rsq', e.toLinearEquiv.apply_symm_apply]

def Equiv.trans {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    {RL₃ : RestrictedLie K L₃} (e₁ : Equiv RL₁ RL₂) (e₂ : Equiv RL₂ RL₃) :
    Equiv RL₁ RL₃ where
  toLinearEquiv := e₁.toLinearEquiv.trans e₂.toLinearEquiv
  map_bracket' x y := by
    simp only [LinearEquiv.trans_apply, e₁.map_bracket', e₂.map_bracket']
  map_rsq' x := by
    simp only [LinearEquiv.trans_apply, e₁.map_rsq', e₂.map_rsq']

def Hom.comp {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    {RL₃ : RestrictedLie K L₃} (g : Hom RL₂ RL₃) (f : Hom RL₁ RL₂) : Hom RL₁ RL₃ where
  toLinearMap := g.toLinearMap.comp f.toLinearMap
  map_bracket' x y := by
    simp only [LinearMap.comp_apply, f.map_bracket', g.map_bracket']
  map_rsq' x := by
    simp only [LinearMap.comp_apply, f.map_rsq', g.map_rsq']

/-- Any surjective Lie homomorphism into a zero-center restricted Lie algebra in characteristic 2
automatically preserves the restricted square. -/
theorem auto_restricted_of_center_zero {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (hZ : RL₂.HasZeroCenter) (f : L₁ →ₗ[K] L₂) (hsurj : Function.Surjective f)
    (hbr : ∀ x y, f (RL₁.bracket x y) = RL₂.bracket (f x) (f y)) (x : L₁) :
    f (RL₁.rsq x) = RL₂.rsq (f x) := by
  apply (module_add_eq_zero (K := K)).mp
  apply hZ
  intro w
  obtain ⟨y, rfl⟩ := hsurj w
  rw [map_add, LinearMap.add_apply, ← hbr, RL₁.ad_rsq, RL₂.ad_rsq, hbr, hbr]
  exact CharTwo.twice K _

/-- Upgrade any Lie algebra isomorphism into a zero-center target to a restricted Lie isomorphism. -/
def Equiv.ofCenterZero {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (hZ : RL₂.HasZeroCenter) (e : L₁ ≃ₗ[K] L₂)
    (hbr : ∀ x y, e (RL₁.bracket x y) = RL₂.bracket (e x) (e y)) :
    Equiv RL₁ RL₂ where
  toLinearEquiv := e
  map_bracket' := hbr
  map_rsq' := auto_restricted_of_center_zero hZ e.toLinearMap e.surjective hbr

theorem hasZeroCenter_of_equiv {RL₁ : RestrictedLie K L₁} {RL₂ : RestrictedLie K L₂}
    (e : Equiv RL₁ RL₂) (hZ : RL₂.HasZeroCenter) : RL₁.HasZeroCenter := by
  intro x hx
  apply e.toLinearEquiv.injective
  rw [map_zero]
  apply hZ
  intro w
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective w
  rw [← e.map_bracket', hx y, map_zero]

/-- Any submodule of a (possibly nonunital) associative `K`-algebra closed under squaring is a
restricted Lie algebra in characteristic two. -/
def ofSubmodule {V : Type} [NonUnitalRing V] [Module K V]
    [IsScalarTower K V V] [SMulCommClass K V V]
    (W : Submodule K V) (hsq : ∀ x ∈ W, x * x ∈ W) : RestrictedLie K W :=
  have hbr : ∀ x ∈ W, ∀ y ∈ W, x * y + y * x ∈ W := by
    intro x hx y hy
    have h := W.sub_mem (hsq (x + y) (W.add_mem hx hy)) (W.add_mem (hsq x hx) (hsq y hy))
    rw [add_mul, mul_add, mul_add, add_comm (y * x), add_add_add_comm, add_sub_cancel_left] at h
    exact h
  { bracket :=
      { toFun := fun x =>
          { toFun := fun y => ⟨x.val * y.val + y.val * x.val, hbr x.val x.prop y.val y.prop⟩
            map_add' := fun y z => Subtype.ext (by
              change x.val * (y.val + z.val) + (y.val + z.val) * x.val =
                (x.val * y.val + y.val * x.val) + (x.val * z.val + z.val * x.val)
              rw [mul_add, add_mul]; abel)
            map_smul' := fun c y => Subtype.ext (by
              change x.val * (c • y.val) + (c • y.val) * x.val = c • (x.val * y.val + y.val * x.val)
              rw [mul_smul_comm, smul_mul_assoc, smul_add]) }
        map_add' := fun x y => by
          ext z
          change (x.val + y.val) * z.val + z.val * (x.val + y.val) =
            (x.val * z.val + z.val * x.val) + (y.val * z.val + z.val * y.val)
          rw [add_mul, mul_add]; abel
        map_smul' := fun c x => by
          ext z
          change (c • x.val) * z.val + z.val * (c • x.val) = c • (x.val * z.val + z.val * x.val)
          rw [smul_mul_assoc, mul_smul_comm, smul_add] }
    rsq := fun x => ⟨x.val * x.val, hsq x.val x.prop⟩
    bracket_self := fun x => Subtype.ext (CharTwo.twice K (x.val * x.val))
    rsq_smul := fun c x => Subtype.ext (by
      change (c • x.val) * (c • x.val) = (c ^ 2) • (x.val * x.val)
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, pow_two])
    rsq_add := fun x y => Subtype.ext (by
      change (x.val + y.val) * (x.val + y.val) =
        x.val * x.val + y.val * y.val + (x.val * y.val + y.val * x.val)
      rw [add_mul, mul_add, mul_add]; abel)
    jacobi := fun x y z => Subtype.ext (by
      change x.val * (y.val * z.val + z.val * y.val) + (y.val * z.val + z.val * y.val) * x.val +
        (y.val * (z.val * x.val + x.val * z.val) + (z.val * x.val + x.val * z.val) * y.val) +
        (z.val * (x.val * y.val + y.val * x.val) + (x.val * y.val + y.val * x.val) * z.val) = 0
      simp only [mul_add, add_mul, mul_assoc]
      have h2 (u : V) : u + u = 0 := CharTwo.twice K u
      calc
        x.val * (y.val * z.val) + x.val * (z.val * y.val) +
            (y.val * (z.val * x.val) + z.val * (y.val * x.val)) +
            (y.val * (z.val * x.val) + y.val * (x.val * z.val) +
              (z.val * (x.val * y.val) + x.val * (z.val * y.val))) +
            (z.val * (x.val * y.val) + z.val * (y.val * x.val) +
              (x.val * (y.val * z.val) + y.val * (x.val * z.val)))
          = (x.val * (y.val * z.val) + x.val * (y.val * z.val)) +
            (x.val * (z.val * y.val) + x.val * (z.val * y.val)) +
            (y.val * (z.val * x.val) + y.val * (z.val * x.val)) +
            (y.val * (x.val * z.val) + y.val * (x.val * z.val)) +
            (z.val * (x.val * y.val) + z.val * (x.val * y.val)) +
            (z.val * (y.val * x.val) + z.val * (y.val * x.val)) := by abel
        _ = 0 := by simp only [h2])
    ad_rsq := fun x y => Subtype.ext (by
      change x.val * x.val * y.val + y.val * (x.val * x.val) =
        x.val * (x.val * y.val + y.val * x.val) + (x.val * y.val + y.val * x.val) * x.val
      simp only [mul_add, add_mul, mul_assoc]
      have h2 (u : V) : u + u = 0 := CharTwo.twice K u
      calc
        x.val * (x.val * y.val) + y.val * (x.val * x.val)
          = x.val * (x.val * y.val) + (x.val * (y.val * x.val) + x.val * (y.val * x.val)) +
              y.val * (x.val * x.val) := by rw [h2, add_zero]
        _ = x.val * (x.val * y.val) + x.val * (y.val * x.val) +
              (x.val * (y.val * x.val) + y.val * (x.val * x.val)) := by abel) }

/-- Quotient of a restricted Lie algebra by a central toral line `K · z₀` (`[z₀, -] = 0`,
`z₀^{[2]} = z₀`). -/
def quotientCentralToral (RL : RestrictedLie K L) (z₀ : L)
    (hbr : ∀ y, RL.bracket z₀ y = 0) (hsq : RL.rsq z₀ = z₀) :
    RestrictedLie K (L ⧸ Submodule.span K {z₀}) :=
  let Z : Submodule K L := Submodule.span K {z₀}
  let q : L →ₗ[K] L ⧸ Z := Submodule.mkQ Z
  have hmemZ : ∀ v ∈ Z, ∃ c : K, c • z₀ = v := fun v hv =>
    Submodule.mem_span_singleton.mp hv
  have hbr_left : ∀ v ∈ Z, ∀ y, RL.bracket v y = 0 := fun v hv y => by
    obtain ⟨c, rfl⟩ := hmemZ v hv
    rw [map_smul, LinearMap.smul_apply, hbr y, smul_zero]
  have hbr_right : ∀ x, ∀ v ∈ Z, RL.bracket x v = 0 := fun x v hv => by
    rw [RL.bracket_comm]; exact hbr_left v hv x
  let qBracket : (L ⧸ Z) →ₗ[K] (L ⧸ Z) →ₗ[K] (L ⧸ Z) :=
    Submodule.liftQ Z
      { toFun := fun x => Submodule.liftQ Z (q.comp (RL.bracket x)) (by
          intro v hv
          rw [LinearMap.mem_ker, LinearMap.comp_apply, hbr_right x v hv, map_zero])
        map_add' := fun x y => by
          apply Submodule.linearMap_qext Z
          ext w
          simp [q]
        map_smul' := fun c x => by
          apply Submodule.linearMap_qext Z
          ext w
          simp [q] }
      (by
        intro v hv
        rw [LinearMap.mem_ker]
        apply Submodule.linearMap_qext Z
        ext w
        simp [q, hbr_left v hv w])
  let qRsq : (L ⧸ Z) → (L ⧸ Z) :=
    Quotient.lift (fun x => q (RL.rsq x)) (by
      intro x y hxy
      have hdiff : x - y ∈ Z := (Submodule.quotientRel_def Z).mp hxy
      obtain ⟨c, hc⟩ := hmemZ (x - y) hdiff
      have hx : x = y + c • z₀ := eq_add_of_sub_eq' (hc.symm)
      rw [hx, RL.rsq_add, RL.rsq_smul, hsq, hbr_right y (c • z₀)
        (Submodule.smul_mem Z c (Submodule.subset_span rfl)), add_zero, map_add]
      have hzero : q ((c ^ 2) • z₀) = 0 := by
        change Submodule.Quotient.mk ((c ^ 2) • z₀) = 0
        exact (Submodule.Quotient.mk_eq_zero Z).mpr
          (Submodule.smul_mem Z (c ^ 2) (Submodule.subset_span rfl))
      rw [hzero, add_zero])
  { bracket := qBracket
    rsq := qRsq
    bracket_self := fun x => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      change q (RL.bracket a a) = 0
      rw [RL.bracket_self, map_zero]
    rsq_smul := fun c x => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      change q (RL.rsq (c • a)) = (c ^ 2) • q (RL.rsq a)
      rw [RL.rsq_smul, map_smul]
    rsq_add := fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Z y
      change q (RL.rsq (a + b)) = q (RL.rsq a) + q (RL.rsq b) + q (RL.bracket a b)
      rw [RL.rsq_add, map_add, map_add]
    jacobi := fun x y z => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Z y
      obtain ⟨c, rfl⟩ := Submodule.Quotient.mk_surjective Z z
      change q (RL.bracket a (RL.bracket b c)) + q (RL.bracket b (RL.bracket c a)) +
        q (RL.bracket c (RL.bracket a b)) = 0
      rw [← map_add, ← map_add, RL.jacobi, map_zero]
    ad_rsq := fun x y => by
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z x
      obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective Z y
      change q (RL.bracket (RL.rsq a) b) = q (RL.bracket a (RL.bracket a b))
      rw [RL.ad_rsq] }

/-- The canonical quotient restricted Lie homomorphism `L → L ⧸ K · z₀`. -/
def quotientCentralToralHom (RL : RestrictedLie K L) (z₀ : L)
    (hbr : ∀ y, RL.bracket z₀ y = 0) (hsq : RL.rsq z₀ = z₀) :
    Hom RL (RL.quotientCentralToral z₀ hbr hsq) where
  toLinearMap := Submodule.mkQ (Submodule.span K {z₀})
  map_bracket' _ _ := rfl
  map_rsq' _ := rfl

/-- Over an algebraically closed field of characteristic two, every square-zero element of the
quotient by a central toral line `K · z₀` (`z₀ ≠ 0`) has a unique square-zero lift. -/
theorem unique_squareZero_lift [IsAlgClosed K] (RL : RestrictedLie K L) (z₀ : L)
    (hbr : ∀ y, RL.bracket z₀ y = 0) (hsq : RL.rsq z₀ = z₀) (hne : z₀ ≠ 0)
    (z : L ⧸ Submodule.span K {z₀})
    (hz : (RL.quotientCentralToral z₀ hbr hsq).rsq z = 0) :
    ∃! x : L, RL.rsq x = 0 ∧ Submodule.mkQ (Submodule.span K {z₀}) x = z := by
  let Z : Submodule K L := Submodule.span K {z₀}
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective Z z
  have hmem : RL.rsq a ∈ Z := (Submodule.Quotient.mk_eq_zero Z).mp hz
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  let p : Polynomial K := Polynomial.X ^ 2 - Polynomial.C c
  have hdeg : p.degree ≠ 0 := by
    have hp : p.natDegree = 2 := by
      have h1 : (Polynomial.X ^ 2 : Polynomial K).natDegree = 2 := Polynomial.natDegree_X_pow 2
      have h2 : (Polynomial.C c : Polynomial K).natDegree = 0 := Polynomial.natDegree_C c
      exact Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by rw [h1, h2]; norm_num) |>.trans h1
    rw [Polynomial.degree_eq_natDegree (by intro h0; rw [h0] at hp; norm_num at hp), hp]
    decide
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hdeg
  have ht2 : t ^ 2 = c := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_zero] at ht
    exact ht
  refine ⟨a + t • z₀, ⟨?_, ?_⟩, ?_⟩
  · rw [RL.rsq_add, RL.rsq_smul, hsq, RL.bracket_comm, map_smul, LinearMap.smul_apply,
      hbr a, smul_zero, add_zero, ← hc, ht2, CharTwo.twice K]
  · rw [map_add, Submodule.mkQ_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero Z).mpr (Submodule.smul_mem Z t (Submodule.subset_span rfl)),
      add_zero]
  · rintro x ⟨hxsq, hxq⟩
    have hdiff : x - a ∈ Z := by
      rw [← Submodule.Quotient.mk_eq_zero Z, ← Submodule.mkQ_apply, map_sub, hxq,
        Submodule.mkQ_apply, sub_self]
    obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.mp hdiff
    have hx : x = a + s • z₀ := eq_add_of_sub_eq' hs.symm
    rw [hx, RL.rsq_add, RL.rsq_smul, hsq, RL.bracket_comm, map_smul, LinearMap.smul_apply,
      hbr a, smul_zero, add_zero, ← hc, ← add_smul] at hxsq
    have hsc : c + s ^ 2 = 0 := by
      by_contra hne0
      exact hne ((smul_eq_zero.mp hxsq).resolve_left hne0)
    have hst : s = t := by
      have hsqeq : (s + t) * (s + t) = 0 := by
        calc
          (s + t) * (s + t) = s ^ 2 + t ^ 2 + (s * t + s * t) := by ring
          _ = s ^ 2 + c := by rw [CharTwo.add_self_eq_zero, add_zero, ht2]
          _ = c + s ^ 2 := add_comm _ _
          _ = 0 := hsc
      exact CharTwo.add_eq_zero.mp (mul_self_eq_zero.mp hsqeq)
    rw [hx, hst]

end RestrictedLie

/-! ### Restricted Lie structure on an `AffineGroup` and on `SL₄` -/

/-- The canonical restricted Lie algebra structure on `G.lie` for any `AffineGroup` in char 2. -/
def restrictedLieOfGroup {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    (G : AffineGroup K A) : RestrictedLie K G.lie :=
  RestrictedLie.ofSubmodule G.lie (fun _ hx => AffineGroup.lie_square hx)

@[simp] theorem restrictedLieOfGroup_rsq {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] (G : AffineGroup K A) (x : G.lie) :
    (restrictedLieOfGroup G).rsq x = G.rsq x := rfl

@[simp] theorem restrictedLieOfGroup_bracket_val {K A : Type} [Field K] [CharP K 2]
    [CommRing A] [Algebra K A] (G : AffineGroup K A) (x y : G.lie) :
    ((restrictedLieOfGroup G).bracket x y).val = x.val * y.val + y.val * x.val := rfl

theorem matrix_trace_mul_self {K : Type} [Field K] [CharP K 2] (x : Matrix (Fin 4) (Fin 4) K) :
    (x * x).trace = x.trace ^ 2 := by
  have hsum : (x * x).trace = ∑ p : Fin 4 × Fin 4, x p.1 p.2 * x p.2 p.1 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact Matrix.mul_apply
  have hsq : x.trace ^ 2 = ∑ p : Fin 4 × Fin 4, if p.1 = p.2 then x p.1 p.2 * x p.2 p.1 else 0 := by
    rw [pow_two, Matrix.trace, Finset.sum_mul_sum]
    have hdiag : (∑ i : Fin 4, ∑ j : Fin 4, x i i * x j j) =
        ∑ i : Fin 4, x i i * x i i := by
      have hoff : ∑ p : Fin 4 × Fin 4, (if p.1 = p.2 then 0 else x p.1 p.1 * x p.2 p.2) = 0 := by
        apply Finset.sum_involution (fun p _ => (p.2, p.1))
        · intro p _
          by_cases h : p.1 = p.2
          · simp [h]
          · have h' : p.2 ≠ p.1 := Ne.symm h
            simp only [h, h', ite_false, mul_comm (x p.2 p.2)]
            exact CharTwo.twice K _
        · intro p _ hp he
          exact absurd (congrArg Prod.fst he).symm (by
            intro h12; apply hp; simp [h12])
        · intro p _; exact Finset.mem_univ _
        · intro p _; rfl
      have hprod : (∑ i : Fin 4, ∑ j : Fin 4, x i i * x j j) =
          ∑ p : Fin 4 × Fin 4, x p.1 p.1 * x p.2 p.2 :=
        (Fintype.sum_prod_type (fun p : Fin 4 × Fin 4 => x p.1 p.1 * x p.2 p.2)).symm
      rw [hprod]
      have hsplit : ∑ p : Fin 4 × Fin 4, x p.1 p.1 * x p.2 p.2 =
          (∑ p : Fin 4 × Fin 4, if p.1 = p.2 then x p.1 p.1 * x p.2 p.2 else 0) +
          (∑ p : Fin 4 × Fin 4, if p.1 = p.2 then 0 else x p.1 p.1 * x p.2 p.2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = p.2 <;> simp [h]
      rw [hsplit, hoff, add_zero, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [Ne.symm hj]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [Matrix.diag_apply]
    rw [hdiag, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum, hsq]
  have hoff : ∑ p : Fin 4 × Fin 4, (if p.1 = p.2 then 0 else x p.1 p.2 * x p.2 p.1) = 0 := by
    apply Finset.sum_involution (fun p _ => (p.2, p.1))
    · intro p _
      by_cases h : p.1 = p.2
      · simp [h]
      · have h' : p.2 ≠ p.1 := Ne.symm h
        simp only [h, h', ite_false, mul_comm (x p.2 p.1)]
        exact CharTwo.twice K _
    · intro p _ hp he
      exact absurd (congrArg Prod.fst he).symm (by intro h12; apply hp; simp [h12])
    · intro p _; exact Finset.mem_univ _
    · intro p _; rfl
  have hsplit : ∑ p : Fin 4 × Fin 4, x p.1 p.2 * x p.2 p.1 =
      (∑ p : Fin 4 × Fin 4, if p.1 = p.2 then x p.1 p.2 * x p.2 p.1 else 0) +
      (∑ p : Fin 4 × Fin 4, if p.1 = p.2 then 0 else x p.1 p.2 * x p.2 p.1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => by by_cases h : p.1 = p.2 <;> simp [h]
  rw [hsplit, hoff, add_zero]

/-- The restricted Lie algebra structure on `sl₄(K)` (commutator and matrix square). -/
def sl4RLie (K : Type) [Field K] [CharP K 2] : RestrictedLie K (SL4.sl4 K) :=
  RestrictedLie.ofSubmodule (SL4.sl4 K) (fun x hx => by
    rw [SL4.mem_sl4] at hx ⊢
    rw [matrix_trace_mul_self, hx, zero_pow (by norm_num : 2 ≠ 0)])

@[simp] theorem sl4RLie_rsq_val {K : Type} [Field K] [CharP K 2] (x : SL4.sl4 K) :
    ((sl4RLie K).rsq x).val = x.val * x.val := rfl

@[simp] theorem sl4RLie_bracket_val {K : Type} [Field K] [CharP K 2] (x y : SL4.sl4 K) :
    ((sl4RLie K).bracket x y).val = x.val * y.val + y.val * x.val := rfl

/-- Restricted Lie isomorphism between `(SL4.group K).lie` and `sl4 K`. -/
def SL4.lieRestrictedEquiv (K : Type) [Field K] [CharP K 2] :
    RestrictedLie.Equiv (restrictedLieOfGroup (SL4.group K)) (sl4RLie K) where
  toLinearEquiv := SL4.lieEquiv K
  map_bracket' x y := Subtype.ext (SL4.lie_bracket_val K x y)
  map_rsq' x := Subtype.ext (SL4.lie_rsq K x)

/-! ### The central toral line `K · I₄ ⊂ sl₄(K)` and `psl₄(K)` -/

section Psl4
variable (K : Type) [Field K] [CharP K 2]

/-- The `4 × 4` identity matrix, lying in `sl₄(K)` in characteristic two since `tr I₄ = 4 = 0`. -/
def I4 : SL4.sl4 K := ⟨1, SL4.tr_one⟩

theorem I4_central (x : SL4.sl4 K) : (sl4RLie K).bracket (I4 K) x = 0 :=
  Subtype.ext (by
    change (1 : Matrix (Fin 4) (Fin 4) K) * x.val + x.val * 1 = 0
    rw [one_mul, mul_one]
    exact CharTwo.twice K x.val)

theorem I4_toral : (sl4RLie K).rsq (I4 K) = I4 K :=
  Subtype.ext (mul_one (1 : Matrix (Fin 4) (Fin 4) K))

theorem I4_ne_zero : I4 K ≠ 0 := by
  intro h
  have h00 := congrArg (fun M : SL4.sl4 K => M.val 0 0) h
  change (1 : K) = 0 at h00
  exact one_ne_zero h00

/-- The central toral line `K · I₄ ⊂ sl₄(K)`. -/
abbrev centerSpan : Submodule K (SL4.sl4 K) := Submodule.span K {I4 K}

/-- The 14-dimensional quotient restricted Lie algebra `psl₄(K) := sl₄(K) ⧸ K · I₄`. -/
abbrev psl4 : Type := SL4.sl4 K ⧸ centerSpan K

/-- The restricted Lie algebra structure on `psl₄(K)`. -/
def psl4RLie : RestrictedLie K (psl4 K) :=
  (sl4RLie K).quotientCentralToral (I4 K) (I4_central K) (I4_toral K)

/-- The canonical quotient map `sl₄(K) → psl₄(K)` as a restricted Lie homomorphism. -/
def projPsl4 : RestrictedLie.Hom (sl4RLie K) (psl4RLie K) :=
  (sl4RLie K).quotientCentralToralHom (I4 K) (I4_central K) (I4_toral K)

theorem projPsl4_surjective : Function.Surjective (projPsl4 K) :=
  Submodule.Quotient.mk_surjective (centerSpan K)

theorem projPsl4_I4 : projPsl4 K (I4 K) = 0 := by
  change Submodule.Quotient.mk (I4 K) = 0
  exact (Submodule.Quotient.mk_eq_zero (centerSpan K)).mpr (Submodule.subset_span rfl)

/-- Linear map killing the `(3, 3)` entry by adding `M₃₃ • I₄`. -/
def zero33 : SL4.sl4 K →ₗ[K] SL4.sl4 K where
  toFun M := M + (M.val 3 3) • I4 K
  map_add' M N := by
    apply Subtype.ext; ext i j
    simp only [Submodule.coe_add, Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, add_mul]
    abel
  map_smul' c M := by
    apply Subtype.ext; ext i j
    simp only [Submodule.coe_add, Submodule.coe_smul, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, RingHom.id_apply, mul_add]
    ring

theorem zero33_I4 : zero33 K (I4 K) = 0 := by
  apply Subtype.ext; ext i j
  change (1 : Matrix (Fin 4) (Fin 4) K) i j + (1 : K) * (1 : Matrix (Fin 4) (Fin 4) K) i j = 0
  rw [one_mul]
  exact CharTwo.twice K _

theorem projPsl4_zero33 (M : SL4.sl4 K) : projPsl4 K (zero33 K M) = projPsl4 K M := by
  change projPsl4 K (M + (M.val 3 3) • I4 K) = projPsl4 K M
  rw [map_add, map_smul, projPsl4_I4, smul_zero, add_zero]

/-- The canonical linear section `psl₄(K) → sl₄(K)` choosing the representative with zero
`(3, 3)` entry. -/
def secPsl4 : psl4 K →ₗ[K] SL4.sl4 K :=
  Submodule.liftQ (centerSpan K) (zero33 K) (by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.mem_ker, map_smul, zero33_I4, smul_zero])

theorem projPsl4_secPsl4 (z : psl4 K) : projPsl4 K (secPsl4 K z) = z := by
  obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective (centerSpan K) z
  exact projPsl4_zero33 K M

theorem secPsl4_entry33 (z : psl4 K) : (secPsl4 K z).val 3 3 = 0 := by
  obtain ⟨M, rfl⟩ := Submodule.Quotient.mk_surjective (centerSpan K) z
  change M.val 3 3 + M.val 3 3 * (1 : K) = 0
  rw [mul_one]
  exact CharTwo.twice K _

/-- Coordinate functional reading the `(3, 3)` entry of a matrix in `sl₄(K)`. -/
def uCoord : SL4.sl4 K →ₗ[K] K where
  toFun M := M.val 3 3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem uCoord_I4 : uCoord K (I4 K) = 1 := rfl

theorem uCoord_secPsl4 (z : psl4 K) : uCoord K (secPsl4 K z) = 0 :=
  secPsl4_entry33 K z

theorem sl4_decomp (M : SL4.sl4 K) :
    M = secPsl4 K (projPsl4 K M) + uCoord K M • I4 K := by
  apply Subtype.ext; ext i j
  change M.val i j = (M.val i j + M.val 3 3 * (1 : Matrix (Fin 4) (Fin 4) K) i j) +
    M.val 3 3 * (1 : Matrix (Fin 4) (Fin 4) K) i j
  rw [add_assoc, CharTwo.twice K, add_zero]

/-- Elementary off-diagonal matrix `E_{ij} ∈ sl₄(K)` (`i ≠ j`). -/
def elemMat {i j : Fin 4} (hij : i ≠ j) : SL4.sl4 K :=
  ⟨Matrix.single i j (1 : K), by
    rw [SL4.mem_sl4, Matrix.trace]
    refine Finset.sum_eq_zero fun a _ => ?_
    change Matrix.single i j (1 : K) a a = 0
    rw [Matrix.single_apply]
    have hne : ¬ (i = a ∧ j = a) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
    rw [ite_eq_right hne]⟩

omit [CharP K 2] in
theorem elemMat_comm_apply (M : Matrix (Fin 4) (Fin 4) K) (i j a b : Fin 4) :
    (M * Matrix.single i j (1 : K) + Matrix.single i j (1 : K) * M) a b =
      (if j = b then M a i else 0) + (if i = a then M j b else 0) := by
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.single_apply]
  congr 1
  · trans ∑ k : Fin 4, if k = i then (if j = b then M a i else 0) else 0
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = i
      · subst hk; by_cases hj : j = b <;> simp [hj]
      · have hne : i ≠ k := Ne.symm hk
        simp [hk, hne]
    · simp
  · trans ∑ k : Fin 4, if k = j then (if i = a then M j b else 0) else 0
    · refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : k = j
      · subst hk; by_cases hi : i = a <;> simp [hi]
      · have hne : j ≠ k := Ne.symm hk
        simp [hk, hne]
    · simp

/-- `psl₄(K)` has zero center over any field of characteristic two. -/
theorem psl4_center_zero : (psl4RLie K).HasZeroCenter := by
  intro z hz
  set M : SL4.sl4 K := secPsl4 K z
  have hcomm : ∀ N : SL4.sl4 K, ∀ a b : Fin 4, a ≠ b →
      (M.val * N.val + N.val * M.val) a b = 0 := by
    intro N a b hab
    have hq : projPsl4 K ((sl4RLie K).bracket M N) = 0 := by
      rw [(projPsl4 K).map_bracket, projPsl4_secPsl4, hz]
    have hmem : (sl4RLie K).bracket M N ∈ centerSpan K :=
      (Submodule.Quotient.mk_eq_zero (centerSpan K)).mp hq
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    have he := congrArg (fun X : SL4.sl4 K => X.val a b) hc.symm
    change (M.val * N.val + N.val * M.val) a b = c * (1 : Matrix (Fin 4) (Fin 4) K) a b at he
    rw [he, Matrix.one_apply_ne hab, mul_zero]
  have hoff : ∀ a b : Fin 4, a ≠ b → M.val a b = 0 := by
    intro a b hab
    have hex : ∃ j : Fin 4, j ≠ a ∧ j ≠ b := by
      fin_cases a <;> fin_cases b <;> simp_all <;> decide
    obtain ⟨j, hja, hjb⟩ := hex
    have h0 := hcomm (elemMat K (Ne.symm hjb)) a j (Ne.symm hja)
    rw [elemMat, elemMat_comm_apply, ite_eq_left rfl, ite_eq_right (Ne.symm hab), add_zero] at h0
    exact h0
  have hdiag : ∀ i : Fin 4, M.val i i = 0 := by
    intro i
    by_cases hi3 : i = 3
    · subst hi3; exact secPsl4_entry33 K z
    · have h0 := hcomm (elemMat K hi3) i 3 hi3
      rw [elemMat, elemMat_comm_apply, ite_eq_left rfl, ite_eq_left rfl,
        secPsl4_entry33 K z, add_zero] at h0
      exact h0
  have hM0 : M = 0 := by
    apply Subtype.ext; ext a b
    by_cases hab : a = b
    · subst hab; exact hdiag a
    · exact hoff a b hab
  rw [← projPsl4_secPsl4 K z]
  change projPsl4 K M = 0
  rw [hM0, map_zero]

/-- Over an algebraically closed field of characteristic two, every square-zero element of
`psl₄(K)` has a unique square-zero lift to `sl₄(K)`. -/
theorem psl4_unique_squareZero_lift [IsAlgClosed K] (z : psl4 K)
    (hz : (psl4RLie K).rsq z = 0) :
    ∃! M : SL4.sl4 K, M.val * M.val = 0 ∧ projPsl4 K M = z := by
  obtain ⟨M, ⟨hMsq, hMq⟩, huniq⟩ :=
    (sl4RLie K).unique_squareZero_lift (I4 K) (I4_central K) (I4_toral K) (I4_ne_zero K) z hz
  refine ⟨M, ⟨congrArg Subtype.val hMsq, hMq⟩, ?_⟩
  rintro N ⟨hNsq, hNq⟩
  exact huniq N ⟨Subtype.ext hNsq, hNq⟩

end Psl4

/-! ### Explicit 14-dimensional Chevalley restricted Lie algebra `g₂` and `g₂ ≃ psl₄` -/

section G2Chevalley

/-- Boolean-to-field embedding; a ring homomorphism `(Bool, xor, and) → (K, +, *)` in char 2. -/
def boolToK (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

theorem boolToK_xor {K : Type} [Field K] [CharP K 2] (a b : Bool) :
    boolToK K (xor a b) = boolToK K a + boolToK K b := by
  cases a <;> cases b <;> simp [boolToK, CharTwo.add_self_eq_zero]

theorem boolToK_and {K : Type} [Field K] (a b : Bool) :
    boolToK K (a && b) = boolToK K a * boolToK K b := by
  cases a <;> cases b <;> simp [boolToK]

/-- The 6 positive roots of `DegreeTable.typeG2` in simple-root coordinates `(c₀, c₁)`. -/
def g2PosRoot : Fin 6 → Fin 2 → ℤ
  | ⟨0, _⟩ => ![0, 1]
  | ⟨1, _⟩ => ![1, 0]
  | ⟨2, _⟩ => ![1, 1]
  | ⟨3, _⟩ => ![2, 1]
  | ⟨4, _⟩ => ![3, 1]
  | ⟨5, _⟩ => ![3, 2]

/-- The 6 positive coroots of `DegreeTable.typeG2` in simple-coroot coordinates. -/
def g2PosCoroot : Fin 6 → Fin 2 → ℤ
  | ⟨0, _⟩ => ![0, 1]
  | ⟨1, _⟩ => ![1, 0]
  | ⟨2, _⟩ => ![1, 3]
  | ⟨3, _⟩ => ![2, 3]
  | ⟨4, _⟩ => ![1, 1]
  | ⟨5, _⟩ => ![1, 2]

/-- Bourbaki Cartan matrix of `G₂`, provably equal to `DegreeTable.typeG2.C`. -/
def g2Cartan : Fin 2 → Fin 2 → ℤ
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => -1
  | ⟨1, _⟩, ⟨0, _⟩ => -3
  | ⟨1, _⟩, ⟨1, _⟩ => 2

theorem g2Cartan_eq (i j : Fin 2) : DegreeTable.typeG2.C i j = g2Cartan i j := by
  fin_cases i <;> fin_cases j <;> decide

theorem g2PosRoot_mem (k : Fin 6) : g2PosRoot k ∈ DegreeTable.typeG2.posRoots := by
  fin_cases k <;> decide

theorem g2PosRoot_surj :
    Finset.univ.image g2PosRoot = DegreeTable.typeG2.posRoots := by
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; exact g2PosRoot_mem k
  · intro hv
    have hmem : v ∈ DegreeTable.toFinsetOfList 2 (DegreeTable.treeG2.toRoots) := hv
    simp only [DegreeTable.toFinsetOfList, List.mem_toFinset, List.mem_map] at hmem
    obtain ⟨l, hl, rfl⟩ := hmem
    change l ∈ [[0, 1], [1, 0], [1, 1], [2, 1], [3, 1], [3, 2]] at hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨0, by funext i; fin_cases i <;> decide⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨1, by funext i; fin_cases i <;> decide⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨2, by funext i; fin_cases i <;> decide⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨3, by funext i; fin_cases i <;> decide⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨4, by funext i; fin_cases i <;> decide⟩
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨5, by funext i; fin_cases i <;> decide⟩
    cases hl

theorem g2PosCoroot_eq (k : Fin 6) :
    DegreeTable.typeG2.coroot (g2PosRoot k) = g2PosCoroot k := by
  fin_cases k <;> (funext i; fin_cases i <;> decide)

/-- All 12 roots of `typeG2`: indices `0..5` positive, `6..11` negative. -/
def g2Root (k : Fin 12) : Fin 2 → ℤ :=
  if h : k.val < 6 then g2PosRoot ⟨k.val, h⟩
  else -g2PosRoot ⟨k.val - 6, by omega⟩

/-- The corresponding 12 coroots of `typeG2`. -/
def g2Coroot (k : Fin 12) : Fin 2 → ℤ :=
  if h : k.val < 6 then g2PosCoroot ⟨k.val, h⟩
  else -g2PosCoroot ⟨k.val - 6, by omega⟩

theorem g2Root_injective : Function.Injective g2Root := by
  intro a b h
  have : ∀ i : Fin 2, g2Root a i = g2Root b i := fun i => congrFun h i
  revert this
  fin_cases a <;> fin_cases b <;> decide

/-- Cartan pairing `⟨α, α_m^∨⟩` using the Bourbaki Cartan matrix `[[2, -1], [-3, 2]]` of `typeG2`. -/
def g2PairCartan (α : Fin 2 → ℤ) (m : Fin 2) : ℤ :=
  α 0 * g2Cartan 0 m + α 1 * g2Cartan 1 m

theorem g2PairCartan_eq (α : Fin 2 → ℤ) (m : Fin 2) :
    g2PairCartan α m = DegreeTable.cartanPair DegreeTable.typeG2.C α (DegreeTable.unitVec m) := by
  rw [DegreeTable.cartanPair_unitVec_right, Fin.sum_univ_two, g2PairCartan, g2Cartan_eq, g2Cartan_eq]

/-- Boolean membership test for the 12 roots of `typeG2`. -/
def isG2Root (v : Fin 2 → ℤ) : Bool :=
  (List.finRange 12).any fun k => decide (g2Root k 0 = v 0 ∧ g2Root k 1 = v 1)

/-- The Chevalley root-string integer `p(α, β) = max {p ≥ 0 | β - pα ∈ Φ}` for `G₂`. -/
def g2StringP (α β : Fin 2 → ℤ) : ℕ :=
  if isG2Root (β - α) then
    if isG2Root (β - 2 • α) then
      if isG2Root (β - 3 • α) then 3 else 2
    else 1
  else 0

theorem g2StringP_exact :
    ∀ k l : Fin 12, isG2Root (g2Root l - ((g2StringP (g2Root k) (g2Root l) + 1 : ℕ) : ℤ) • g2Root k) = false := by
  decide

/-- Mod-2 Chevalley structure constants `c(a, b, r)` for the 14-dimensional Lie algebra `g₂`
(basis `0, 1` = Cartan `h₀, h₁`; basis `2..13` = root vectors `E_α`). -/
def g2StructB (a b r : Fin 14) : Bool :=
  if ha : a.val < 2 then
    if hb : b.val < 2 then false
    else if r = b then
      (g2PairCartan (g2Root ⟨b.val - 2, by omega⟩) ⟨a.val, ha⟩ % 2 != 0)
    else false
  else
    let k : Fin 12 := ⟨a.val - 2, by omega⟩
    if hb : b.val < 2 then
      if r = a then
        (g2PairCartan (g2Root k) ⟨b.val, hb⟩ % 2 != 0)
      else false
    else
      let l : Fin 12 := ⟨b.val - 2, by omega⟩
      let s : Fin 2 → ℤ := g2Root k + g2Root l
      if s 0 = 0 ∧ s 1 = 0 then
        if hr : r.val < 2 then (g2Coroot k ⟨r.val, hr⟩ % 2 != 0) else false
      else if hr : r.val < 2 then false
      else
        let m : Fin 12 := ⟨r.val - 2, by omega⟩
        if g2Root m 0 = s 0 ∧ g2Root m 1 = s 1 then
          ((g2StringP (g2Root k) (g2Root l) + 1) % 2 == 1)
        else false

/-- The 4 weights `ε₁=(1,0), ε₂=(1,1), ε₃=(-2,-1), ε₄=(0,0)` of `change_type.py` whose ordered
differences `w_i - w_j` (`i ≠ j`) biject onto the 12 roots of `typeG2`. -/
def g2Weight : Fin 4 → Fin 2 → ℤ
  | ⟨0, _⟩ => ![1, 0]
  | ⟨1, _⟩ => ![1, 1]
  | ⟨2, _⟩ => ![-2, -1]
  | ⟨3, _⟩ => ![0, 0]

/-- The matrix index pair `(i, j)` (`i ≠ j`) assigned to each of the 12 roots of `typeG2`. -/
def g2RootPair : Fin 12 → Fin 4 × Fin 4
  | ⟨0, _⟩  => (1, 0) -- (0, 1)
  | ⟨1, _⟩  => (0, 3) -- (1, 0)
  | ⟨2, _⟩  => (1, 3) -- (1, 1)
  | ⟨3, _⟩  => (3, 2) -- (2, 1)
  | ⟨4, _⟩  => (0, 2) -- (3, 1)
  | ⟨5, _⟩  => (1, 2) -- (3, 2)
  | ⟨6, _⟩  => (0, 1) -- (0, -1)
  | ⟨7, _⟩  => (3, 0) -- (-1, 0)
  | ⟨8, _⟩  => (3, 1) -- (-1, -1)
  | ⟨9, _⟩  => (2, 3) -- (-2, -1)
  | ⟨10, _⟩ => (2, 0) -- (-3, -1)
  | ⟨11, _⟩ => (2, 1) -- (-3, -2)

theorem g2RootPair_spec (k : Fin 12) :
    g2Weight (g2RootPair k).1 - g2Weight (g2RootPair k).2 = g2Root k ∧
      (g2RootPair k).1 ≠ (g2RootPair k).2 := by
  constructor
  · funext m; revert k m; decide
  · revert k; decide

theorem g2RootPair_injective : Function.Injective g2RootPair := by
  intro a b h; revert h; fin_cases a <;> fin_cases b <;> decide

/-- Boolean `4 × 4` matrix corresponding to basis vector `a : Fin 14` of `g₂`:
`h₀ ↦ E₁₁ + E₂₂`, `h₁ ↦ E₀₀ + E₁₁`, `E_α ↦ E_{g2RootPair α}`. -/
def g2MatB (a : Fin 14) (i j : Fin 4) : Bool :=
  match a with
  | ⟨0, _⟩ => (i == 1 && j == 1) || (i == 2 && j == 2)
  | ⟨1, _⟩ => (i == 0 && j == 0) || (i == 1 && j == 1)
  | ⟨n + 2, h⟩ =>
    let p := g2RootPair ⟨n, by omega⟩
    (i == p.1) && (j == p.2)

/-- Boolean `4 × 4` matrix multiplication over `𝔽₂`. -/
def mulMatB (A B : Fin 4 → Fin 4 → Bool) (i j : Fin 4) : Bool :=
  xor (xor (A i 0 && B 0 j) (A i 1 && B 1 j))
      (xor (A i 2 && B 2 j) (A i 3 && B 3 j))

/-- Boolean `4 × 4` quotient representative with zero `(3, 3)` entry. -/
def quotMatB (A : Fin 4 → Fin 4 → Bool) (i j : Fin 4) : Bool :=
  xor (A i j) (if i == j then A 3 3 else false)

/-- Linear combination of `g2MatB` with boolean coefficients `f : Fin 14 → Bool`. -/
def combMatB (f : Fin 14 → Bool) (i j : Fin 4) : Bool :=
  (List.finRange 14).foldl (fun acc r => xor acc (f r && g2MatB r i j)) false

theorem g2StructB_symm : ∀ a b r : Fin 14, g2StructB a b r = g2StructB b a r := by decide
theorem g2StructB_diag : ∀ a r : Fin 14, g2StructB a a r = false := by decide

private theorem g2MatB_trace :
    ∀ a : Fin 14,
      xor (xor (xor (g2MatB a 0 0) (g2MatB a 1 1)) (g2MatB a 2 2)) (g2MatB a 3 3) = false := by
  decide

private theorem g2MatB_33 : ∀ a : Fin 14, g2MatB a 3 3 = false := by decide
private theorem g2MatB_22 : ∀ a : Fin 14, g2MatB a 2 2 = decide (a = ⟨0, by omega⟩) := by decide
private theorem g2MatB_00 : ∀ a : Fin 14, g2MatB a 0 0 = decide (a = ⟨1, by omega⟩) := by decide
private theorem g2MatB_11 :
    ∀ a : Fin 14, g2MatB a 1 1 = decide (a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩) := by decide

private theorem g2MatB_root :
    ∀ (a : Fin 14) (k : Fin 12),
      g2MatB a (g2RootPair k).1 (g2RootPair k).2 = decide (a = ⟨k.val + 2, by omega⟩) := by
  decide

private def g2PairInv (i j : Fin 4) : Fin 12 :=
  match i, j with
  | ⟨1, _⟩, ⟨0, _⟩ => 0
  | ⟨0, _⟩, ⟨3, _⟩ => 1
  | ⟨1, _⟩, ⟨3, _⟩ => 2
  | ⟨3, _⟩, ⟨2, _⟩ => 3
  | ⟨0, _⟩, ⟨2, _⟩ => 4
  | ⟨1, _⟩, ⟨2, _⟩ => 5
  | ⟨0, _⟩, ⟨1, _⟩ => 6
  | ⟨3, _⟩, ⟨0, _⟩ => 7
  | ⟨3, _⟩, ⟨1, _⟩ => 8
  | ⟨2, _⟩, ⟨3, _⟩ => 9
  | ⟨2, _⟩, ⟨0, _⟩ => 10
  | ⟨2, _⟩, ⟨1, _⟩ => 11
  | _, _ => 0

private theorem g2PairInv_spec :
    ∀ i j : Fin 4, i ≠ j →
      g2RootPair (g2PairInv i j) = (i, j) ∧
        ∀ a : Fin 14, g2MatB a i j = decide (a = ⟨(g2PairInv i j).val + 2, by omega⟩) := by
  decide

/-- All 196 ordered Chevalley brackets of `g₂` agree with matrix commutators in `psl₄(𝔽₂)`. -/
theorem g2_brackets_match_psl4_bool :
    ∀ a b : Fin 14, ∀ i j : Fin 4,
      quotMatB (fun u v => xor (mulMatB (g2MatB a) (g2MatB b) u v)
        (mulMatB (g2MatB b) (g2MatB a) u v)) i j =
      combMatB (fun r => g2StructB a b r) i j := by
  decide

/-- All 14 basis restricted squares of `g₂` (`h_m^{[2]} = h_m`, `E_α^{[2]} = 0`) agree with
matrix squares in `psl₄(𝔽₂)`. -/
theorem g2_squares_match_psl4_bool :
    ∀ a : Fin 14, ∀ i j : Fin 4,
      quotMatB (mulMatB (g2MatB a) (g2MatB a)) i j =
      if a.val < 2 then g2MatB a i j else false := by
  decide

/-- The 14-dimensional vector space `g₂(K) := Fin 14 → K` (Cartan `0, 1`, roots `2..13`). -/
abbrev g2Lie (K : Type) := Fin 14 → K

section G2OverField
variable (K : Type) [Field K] [CharP K 2]

/-- Matrix representative in `sl₄(K)` of the `a`-th Chevalley basis vector of `g₂`. -/
def g2BasisMat (a : Fin 14) : SL4.sl4 K :=
  ⟨Matrix.of fun i j => boolToK K (g2MatB a i j), by
    rw [SL4.mem_sl4, Matrix.trace, Fin.sum_univ_four]
    change boolToK K (g2MatB a 0 0) + boolToK K (g2MatB a 1 1) +
      boolToK K (g2MatB a 2 2) + boolToK K (g2MatB a 3 3) = 0
    rw [← boolToK_xor, ← boolToK_xor, ← boolToK_xor, g2MatB_trace a]
    rfl⟩

/-- The Chevalley Lie bracket on `g2Lie K`, defined directly from `DegreeTable.typeG2`. -/
def g2Bracket : g2Lie K →ₗ[K] g2Lie K →ₗ[K] g2Lie K where
  toFun x :=
    { toFun := fun y r => ∑ a : Fin 14, ∑ b : Fin 14, x a * y b * boolToK K (g2StructB a b r)
      map_add' := fun y z => by
        funext r
        simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c y => by
        funext r
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        ring }
  map_add' x y := by
    apply LinearMap.ext; intro z; funext r
    change ∑ a : Fin 14, ∑ b : Fin 14, (x a + y a) * z b * boolToK K (g2StructB a b r) =
      (∑ a : Fin 14, ∑ b : Fin 14, x a * z b * boolToK K (g2StructB a b r)) +
      (∑ a : Fin 14, ∑ b : Fin 14, y a * z b * boolToK K (g2StructB a b r))
    simp only [add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext; intro z; funext r
    change ∑ a : Fin 14, ∑ b : Fin 14, (c * x a) * z b * boolToK K (g2StructB a b r) =
      c * ∑ a : Fin 14, ∑ b : Fin 14, x a * z b * boolToK K (g2StructB a b r)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

/-- The Chevalley restricted square on `g2Lie K` (`h_m^{[2]} = h_m`, `E_α^{[2]} = 0`, polarized
by `g2Bracket`). -/
def g2Rsq (x : g2Lie K) : g2Lie K := fun r =>
  (if r.val < 2 then x r ^ 2 else 0) +
    ∑ a : Fin 14, ∑ b : Fin 14, if a < b then x a * x b * boolToK K (g2StructB a b r) else 0

/-- Linear map `g₂(K) → sl₄(K)` sending Chevalley basis vectors to `g2BasisMat`. -/
def g2ToSl4 : g2Lie K →ₗ[K] SL4.sl4 K where
  toFun x := ∑ a : Fin 14, x a • g2BasisMat K a
  map_add' x y := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

/-- Linear map `g₂(K) → psl₄(K)` matching `change_type.py`. -/
def g2ToPsl4Linear : g2Lie K →ₗ[K] psl4 K :=
  (projPsl4 K).toLinearMap.comp (g2ToSl4 K)

/-- Inverse coordinate extraction `sl₄(K) → g₂(K)` vanishing on `K · I₄`. -/
def sl4ToG2 : SL4.sl4 K →ₗ[K] g2Lie K where
  toFun M a :=
    match a with
    | ⟨0, _⟩ => M.val 2 2 + M.val 3 3
    | ⟨1, _⟩ => M.val 0 0 + M.val 3 3
    | ⟨n + 2, h⟩ =>
      let p := g2RootPair ⟨n, by omega⟩
      M.val p.1 p.2
  map_add' M N := by
    funext a
    match a with
    | ⟨0, _⟩ =>
      change (M.val 2 2 + N.val 2 2) + (M.val 3 3 + N.val 3 3) =
        (M.val 2 2 + M.val 3 3) + (N.val 2 2 + N.val 3 3)
      abel
    | ⟨1, _⟩ =>
      change (M.val 0 0 + N.val 0 0) + (M.val 3 3 + N.val 3 3) =
        (M.val 0 0 + M.val 3 3) + (N.val 0 0 + N.val 3 3)
      abel
    | ⟨n + 2, h⟩ => rfl
  map_smul' c M := by
    funext a
    match a with
    | ⟨0, _⟩ =>
      change c * M.val 2 2 + c * M.val 3 3 = c * (M.val 2 2 + M.val 3 3)
      rw [mul_add]
    | ⟨1, _⟩ =>
      change c * M.val 0 0 + c * M.val 3 3 = c * (M.val 0 0 + M.val 3 3)
      rw [mul_add]
    | ⟨n + 2, h⟩ => rfl

theorem sl4ToG2_I4 : sl4ToG2 K (I4 K) = 0 := by
  funext a
  match a with
  | ⟨0, _⟩ => exact CharTwo.add_self_eq_zero (1 : K)
  | ⟨1, _⟩ => exact CharTwo.add_self_eq_zero (1 : K)
  | ⟨n + 2, h⟩ =>
    change (1 : Matrix (Fin 4) (Fin 4) K) (g2RootPair ⟨n, by omega⟩).1 (g2RootPair ⟨n, by omega⟩).2 = 0
    exact Matrix.one_apply_ne (g2RootPair_spec ⟨n, by omega⟩).2

/-- Inverse linear map `psl₄(K) → g₂(K)`. -/
def psl4ToG2Linear : psl4 K →ₗ[K] g2Lie K :=
  Submodule.liftQ (centerSpan K) (sl4ToG2 K) (by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.mem_ker, map_smul, sl4ToG2_I4, smul_zero])

private theorem g2BasisMat_apply (a : Fin 14) (i j : Fin 4) :
    (g2BasisMat K a).val i j = boolToK K (g2MatB a i j) := rfl

private theorem sl4ToG2_g2BasisMat (a b : Fin 14) :
    sl4ToG2 K (g2BasisMat K a) b = if a = b then 1 else 0 := by
  have h00 : (g2BasisMat K a).val 3 3 = 0 := by
    rw [g2BasisMat_apply, g2MatB_33 a]; rfl
  match b with
  | ⟨0, _⟩ =>
    change (g2BasisMat K a).val 2 2 + (g2BasisMat K a).val 3 3 = _
    rw [h00, add_zero, g2BasisMat_apply, g2MatB_22 a]
    by_cases ha : a = ⟨0, by omega⟩ <;> simp [ha, boolToK]
  | ⟨1, _⟩ =>
    change (g2BasisMat K a).val 0 0 + (g2BasisMat K a).val 3 3 = _
    rw [h00, add_zero, g2BasisMat_apply, g2MatB_00 a]
    by_cases ha : a = ⟨1, by omega⟩ <;> simp [ha, boolToK]
  | ⟨n + 2, hn⟩ =>
    let k : Fin 12 := ⟨n, by omega⟩
    change (g2BasisMat K a).val (g2RootPair k).1 (g2RootPair k).2 = _
    rw [g2BasisMat_apply, g2MatB_root a k]
    by_cases ha : a = ⟨n + 2, hn⟩ <;> simp [ha, boolToK, k]

private theorem g2ToSl4_sl4ToG2 (M : SL4.sl4 K) :
    g2ToSl4 K (sl4ToG2 K M) = zero33 K M := by
  apply Subtype.ext; ext i j
  set c : g2Lie K := sl4ToG2 K M
  change (∑ a : Fin 14, c a • g2BasisMat K a).val i j =
    M.val i j + M.val 3 3 * (1 : Matrix (Fin 4) (Fin 4) K) i j
  have hsum : (∑ a : Fin 14, c a • g2BasisMat K a).val i j =
      ∑ a : Fin 14, c a * boolToK K (g2MatB a i j) := by
    rw [Submodule.coe_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => rfl
  rw [hsum]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.one_apply_eq, mul_one]
    fin_cases i
    · change ∑ a : Fin 14, c a * boolToK K (g2MatB a 0 0) = M.val 0 0 + M.val 3 3
      rw [Finset.sum_eq_single (1 : Fin 14)]
      · rw [g2MatB_00]; simp [boolToK, c, sl4ToG2]
      · intro a _ ha; rw [g2MatB_00]; simp [ha, boolToK]
      · intro h; exact absurd (Finset.mem_univ _) h
    · change ∑ a : Fin 14, c a * boolToK K (g2MatB a 1 1) = M.val 1 1 + M.val 3 3
      have hpair : ∑ a : Fin 14, c a * boolToK K (g2MatB a 1 1) = c 0 + c 1 := by
        have hsub : ∑ a : Fin 14, c a * boolToK K (g2MatB a 1 1) =
            ∑ a ∈ ({(0 : Fin 14), 1} : Finset (Fin 14)), c a * boolToK K (g2MatB a 1 1) := by
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
          rw [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          rw [g2MatB_11]
          have hf : decide (a = ⟨0, by omega⟩ ∨ a = ⟨1, by omega⟩) = false :=
            decide_eq_false (not_or.mpr ⟨ha.1, ha.2⟩)
          rw [hf]; simp [boolToK]
        rw [hsub, Finset.sum_pair (by decide : (0 : Fin 14) ≠ 1)]
        simp [g2MatB, boolToK]
      rw [hpair]
      change (M.val 2 2 + M.val 3 3) + (M.val 0 0 + M.val 3 3) = M.val 1 1 + M.val 3 3
      have htr : M.val 0 0 + M.val 1 1 + M.val 2 2 + M.val 3 3 = 0 :=
        (Fin.sum_univ_four _).symm.trans M.prop
      apply CharTwo.add_eq_zero.mp
      calc
        (M.val 2 2 + M.val 3 3) + (M.val 0 0 + M.val 3 3) + (M.val 1 1 + M.val 3 3)
            = (M.val 0 0 + M.val 1 1 + M.val 2 2 + M.val 3 3) + (M.val 3 3 + M.val 3 3) := by abel
        _ = 0 := by rw [htr, CharTwo.twice K, add_zero]
    · change ∑ a : Fin 14, c a * boolToK K (g2MatB a 2 2) = M.val 2 2 + M.val 3 3
      rw [Finset.sum_eq_single (0 : Fin 14)]
      · rw [g2MatB_22]; simp [boolToK, c, sl4ToG2]
      · intro a _ ha; rw [g2MatB_22]; simp [ha, boolToK]
      · intro h; exact absurd (Finset.mem_univ _) h
    · change ∑ a : Fin 14, c a * boolToK K (g2MatB a 3 3) = M.val 3 3 + M.val 3 3
      have h0 : ∑ a : Fin 14, c a * boolToK K (g2MatB a 3 3) = 0 :=
        Finset.sum_eq_zero fun a _ => by rw [g2MatB_33]; simp [boolToK]
      rw [h0, CharTwo.twice K]
  · rw [Matrix.one_apply_ne hij, mul_zero, add_zero]
    obtain ⟨hpair, hmat⟩ := g2PairInv_spec i j hij
    set k : Fin 12 := g2PairInv i j
    set a₀ : Fin 14 := ⟨k.val + 2, by omega⟩
    rw [Finset.sum_eq_single a₀]
    · rw [hmat a₀]
      have hd : decide (a₀ = a₀) = true := decide_eq_true rfl
      rw [hd]
      change c a₀ * 1 = M.val i j
      rw [mul_one]
      change M.val (g2RootPair k).1 (g2RootPair k).2 = M.val i j
      rw [hpair]
    · intro a _ ha
      rw [hmat a]
      have hd : decide (a = a₀) = false := decide_eq_false ha
      rw [hd]
      change c a * 0 = 0
      exact mul_zero _
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Linear equivalence `g₂(K) ≃ₗ[K] psl₄(K)`. -/
def g2ToPsl4Equiv : g2Lie K ≃ₗ[K] psl4 K :=
  LinearEquiv.ofLinearMap (g2ToPsl4Linear K) (psl4ToG2Linear K)
    (by
      apply Submodule.linearMap_qext (centerSpan K)
      ext M
      change projPsl4 K (g2ToSl4 K (sl4ToG2 K M)) = projPsl4 K M
      rw [g2ToSl4_sl4ToG2, projPsl4_zero33])
    (by
      ext a b
      change sl4ToG2 K (g2ToSl4 K (Pi.single a (1 : K) : g2Lie K)) b =
        (Pi.single a (1 : K) : g2Lie K) b
      have hsingle : g2ToSl4 K (Pi.single a (1 : K) : g2Lie K) = g2BasisMat K a := by
        change ∑ c : Fin 14, (Pi.single a (1 : K) : g2Lie K) c • g2BasisMat K c = g2BasisMat K a
        rw [Finset.sum_eq_single a]
        · simp
        · intro c _ hca; simp [Pi.single_eq_of_ne hca]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      rw [hsingle, sl4ToG2_g2BasisMat, Pi.single_apply]
      by_cases hab : a = b <;> simp [hab, eq_comm])

private theorem boolToK_mulMatB (A B : Fin 4 → Fin 4 → Bool) (i j : Fin 4) :
    boolToK K (mulMatB A B i j) =
      (Matrix.of (fun u v => boolToK K (A u v)) * Matrix.of (fun u v => boolToK K (B u v))) i j := by
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [mulMatB, Matrix.of_apply, boolToK_xor, boolToK_and]
  abel

private theorem boolToK_quotMatB (A : Fin 4 → Fin 4 → Bool) (i j : Fin 4) :
    boolToK K (quotMatB A i j) =
      boolToK K (A i j) + boolToK K (A 3 3) * (1 : Matrix (Fin 4) (Fin 4) K) i j := by
  simp only [quotMatB, boolToK_xor]
  congr 1
  by_cases hij : i = j
  · subst hij; simp [Matrix.one_apply_eq]
  · simp [hij, Matrix.one_apply_ne hij, boolToK]

private theorem boolToK_foldl_xor (l : List (Fin 14)) (init : Bool) (g : Fin 14 → Bool) :
    boolToK K (l.foldl (fun acc r => xor acc (g r)) init) =
      boolToK K init + (l.map fun r => boolToK K (g r)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, boolToK_xor, add_assoc]

private theorem boolToK_combMatB (f : Fin 14 → Bool) (i j : Fin 4) :
    boolToK K (combMatB f i j) =
      ∑ r : Fin 14, boolToK K (f r) * boolToK K (g2MatB r i j) := by
  rw [combMatB, boolToK_foldl_xor]
  have h0 : boolToK K false = 0 := rfl
  rw [h0, zero_add]
  have hlist : (List.finRange 14).map (fun r => boolToK K (f r && g2MatB r i j)) =
      (List.finRange 14).map (fun r => boolToK K (f r) * boolToK K (g2MatB r i j)) := by
    congr 1; funext r; exact boolToK_and (f r) (g2MatB r i j)
  rw [hlist, ← Fin.sum_univ_def]

private theorem g2BasisMat_bracket (a b : Fin 14) :
    (psl4RLie K).bracket (projPsl4 K (g2BasisMat K a)) (projPsl4 K (g2BasisMat K b)) =
      ∑ r : Fin 14, boolToK K (g2StructB a b r) • projPsl4 K (g2BasisMat K r) := by
  rw [← (projPsl4 K).map_bracket]
  have hzero : zero33 K ((sl4RLie K).bracket (g2BasisMat K a) (g2BasisMat K b)) =
      ∑ r : Fin 14, boolToK K (g2StructB a b r) • g2BasisMat K r := by
    apply Subtype.ext; ext i j
    have hL : (zero33 K ((sl4RLie K).bracket (g2BasisMat K a) (g2BasisMat K b))).val i j =
        boolToK K (quotMatB (fun u v => xor (mulMatB (g2MatB a) (g2MatB b) u v)
          (mulMatB (g2MatB b) (g2MatB a) u v)) i j) := by
      rw [boolToK_quotMatB, boolToK_xor, boolToK_xor,
        boolToK_mulMatB, boolToK_mulMatB, boolToK_mulMatB, boolToK_mulMatB]
      rfl
    have hR : (∑ r : Fin 14, boolToK K (g2StructB a b r) • g2BasisMat K r).val i j =
        boolToK K (combMatB (fun r => g2StructB a b r) i j) := by
      rw [boolToK_combMatB, Submodule.coe_sum, Matrix.sum_apply]
      rfl
    rw [hL, hR, g2_brackets_match_psl4_bool a b i j]
  rw [← projPsl4_zero33, hzero, map_sum]
  refine Finset.sum_congr rfl fun r _ => map_smul _ _ _

private theorem g2BasisMat_rsq (a : Fin 14) :
    (psl4RLie K).rsq (projPsl4 K (g2BasisMat K a)) =
      if a.val < 2 then projPsl4 K (g2BasisMat K a) else 0 := by
  rw [← (projPsl4 K).map_rsq]
  have hzero : zero33 K ((sl4RLie K).rsq (g2BasisMat K a)) =
      if a.val < 2 then g2BasisMat K a else 0 := by
    apply Subtype.ext; ext i j
    have hL : (zero33 K ((sl4RLie K).rsq (g2BasisMat K a))).val i j =
        boolToK K (quotMatB (mulMatB (g2MatB a) (g2MatB a)) i j) := by
      rw [boolToK_quotMatB, boolToK_mulMatB, boolToK_mulMatB]
      rfl
    rw [hL, g2_squares_match_psl4_bool a i j]
    split_ifs <;> rfl
  rw [← projPsl4_zero33, hzero]
  split_ifs <;> simp

theorem g2ToPsl4Equiv_bracket (x y : g2Lie K) :
    g2ToPsl4Equiv K (g2Bracket K x y) =
      (psl4RLie K).bracket (g2ToPsl4Equiv K x) (g2ToPsl4Equiv K y) := by
  change projPsl4 K (g2ToSl4 K (g2Bracket K x y)) =
    (psl4RLie K).bracket (projPsl4 K (g2ToSl4 K x)) (projPsl4 K (g2ToSl4 K y))
  have hproj (v : g2Lie K) :
      projPsl4 K (g2ToSl4 K v) = ∑ a : Fin 14, v a • projPsl4 K (g2BasisMat K a) := by
    change projPsl4 K (∑ a : Fin 14, v a • g2BasisMat K a) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  rw [hproj, hproj, hproj]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, g2BasisMat_bracket,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  conv_rhs =>
    arg 2; ext b
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  change (∑ a : Fin 14, ∑ b : Fin 14, x a * y b * boolToK K (g2StructB a b r)) •
      projPsl4 K (g2BasisMat K r) = _
  simp_rw [Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  congr 1; ring

private theorem rsq_sum_fin {L : Type} [AddCommGroup L] [Module K L]
    (RL : RestrictedLie K L) {n : ℕ} (v : Fin n → L) :
    RL.rsq (∑ a : Fin n, v a) =
      (∑ a : Fin n, RL.rsq (v a)) +
        ∑ a : Fin n, ∑ b : Fin n, if a < b then RL.bracket (v a) (v b) else 0 := by
  induction n with
  | zero =>
    simp [RL.rsq_zero]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, RL.rsq_add, ih (fun a => v a.castSucc)]
    have hbr : RL.bracket (∑ a : Fin m, v a.castSucc) (v (Fin.last m)) =
        ∑ a : Fin m, RL.bracket (v a.castSucc) (v (Fin.last m)) := by
      simp only [map_sum, LinearMap.sum_apply]
    rw [hbr]
    have hdiag : ∑ a : Fin (m + 1), RL.rsq (v a) =
        (∑ a : Fin m, RL.rsq (v a.castSucc)) + RL.rsq (v (Fin.last m)) :=
      Fin.sum_univ_castSucc _
    have hpair : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if a < b then RL.bracket (v a) (v b) else 0) =
        (∑ a : Fin m, ∑ b : Fin m, if a < b then RL.bracket (v a.castSucc) (v b.castSucc) else 0) +
        ∑ a : Fin m, RL.bracket (v a.castSucc) (v (Fin.last m)) := by
      rw [Fin.sum_univ_castSucc]
      have hlast : (∑ b : Fin (m + 1), if Fin.last m < b then RL.bracket (v (Fin.last m)) (v b) else 0) = 0 :=
        Finset.sum_eq_zero fun b _ => ite_eq_right (not_lt.mpr (Fin.le_last b))
      rw [hlast, add_zero]
      have hsplit : ∀ a : Fin m,
          (∑ b : Fin (m + 1), if a.castSucc < b then RL.bracket (v a.castSucc) (v b) else 0) =
            (∑ b : Fin m, if a < b then RL.bracket (v a.castSucc) (v b.castSucc) else 0) +
              RL.bracket (v a.castSucc) (v (Fin.last m)) := by
        intro a
        rw [Fin.sum_univ_castSucc, ite_eq_left (Fin.castSucc_lt_last a)]
        rfl
      simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hdiag, hpair]
    abel

theorem g2ToPsl4Equiv_rsq (x : g2Lie K) :
    g2ToPsl4Equiv K (g2Rsq K x) = (psl4RLie K).rsq (g2ToPsl4Equiv K x) := by
  change projPsl4 K (g2ToSl4 K (g2Rsq K x)) = (psl4RLie K).rsq (projPsl4 K (g2ToSl4 K x))
  have hproj (v : g2Lie K) :
      projPsl4 K (g2ToSl4 K v) = ∑ a : Fin 14, v a • projPsl4 K (g2BasisMat K a) := by
    change projPsl4 K (∑ a : Fin 14, v a • g2BasisMat K a) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => map_smul _ _ _
  rw [hproj, hproj, rsq_sum_fin]
  have h1 : ∑ a : Fin 14, (psl4RLie K).rsq (x a • projPsl4 K (g2BasisMat K a)) =
      ∑ r : Fin 14, (if r.val < 2 then x r ^ 2 else 0) • projPsl4 K (g2BasisMat K r) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [(psl4RLie K).rsq_smul, g2BasisMat_rsq]
    split_ifs <;> simp
  have h2 : (∑ a : Fin 14, ∑ b : Fin 14,
        if a < b then (psl4RLie K).bracket (x a • projPsl4 K (g2BasisMat K a))
          (x b • projPsl4 K (g2BasisMat K b)) else 0) =
      ∑ r : Fin 14, (∑ a : Fin 14, ∑ b : Fin 14,
        if a < b then x a * x b * boolToK K (g2StructB a b r) else 0) •
          projPsl4 K (g2BasisMat K r) := by
    have hstep : ∀ a b : Fin 14,
        (if a < b then (psl4RLie K).bracket (x a • projPsl4 K (g2BasisMat K a))
          (x b • projPsl4 K (g2BasisMat K b)) else 0) =
        ∑ r : Fin 14, (if a < b then x a * x b * boolToK K (g2StructB a b r) else 0) •
          projPsl4 K (g2BasisMat K r) := by
      intro a b
      by_cases hab : a < b
      · simp only [hab, ite_true, map_smul, LinearMap.smul_apply, g2BasisMat_bracket,
          Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun r _ => by congr 1; ring
      · simp [hab]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_smul]
  rw [h1, h2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [g2Rsq, add_smul]

/-- The 14-dimensional Chevalley restricted Lie algebra of type `G₂` in characteristic two. -/
def g2RLie : RestrictedLie K (g2Lie K) where
  bracket := g2Bracket K
  rsq := g2Rsq K
  bracket_self x := (g2ToPsl4Equiv K).injective (by
    rw [g2ToPsl4Equiv_bracket, (psl4RLie K).bracket_self, map_zero])
  rsq_smul c x := (g2ToPsl4Equiv K).injective (by
    rw [g2ToPsl4Equiv_rsq, map_smul, (psl4RLie K).rsq_smul, map_smul, g2ToPsl4Equiv_rsq])
  rsq_add x y := (g2ToPsl4Equiv K).injective (by
    rw [g2ToPsl4Equiv_rsq, map_add, (psl4RLie K).rsq_add, map_add, map_add,
      g2ToPsl4Equiv_rsq, g2ToPsl4Equiv_rsq, g2ToPsl4Equiv_bracket])
  jacobi x y z := (g2ToPsl4Equiv K).injective (by
    simp only [map_add, g2ToPsl4Equiv_bracket, (psl4RLie K).jacobi, map_zero])
  ad_rsq x y := (g2ToPsl4Equiv K).injective (by
    rw [g2ToPsl4Equiv_bracket, g2ToPsl4Equiv_rsq, (psl4RLie K).ad_rsq,
      g2ToPsl4Equiv_bracket, g2ToPsl4Equiv_bracket])

/-- Explicit restricted Lie algebra isomorphism `g₂(K) ≃ psl₄(K)` in characteristic two. -/
def g2LieIso : RestrictedLie.Equiv (g2RLie K) (psl4RLie K) where
  toLinearEquiv := g2ToPsl4Equiv K
  map_bracket' := g2ToPsl4Equiv_bracket K
  map_rsq' := g2ToPsl4Equiv_rsq K

theorem g2Lie_center_zero : (g2RLie K).HasZeroCenter :=
  RestrictedLie.hasZeroCenter_of_equiv (g2LieIso K) (psl4_center_zero K)

omit [CharP K 2] in
theorem finrank_g2Lie : Module.finrank K (g2Lie K) = 14 := by
  rw [Module.finrank_pi]; decide

theorem finrank_psl4 : Module.finrank K (psl4 K) = 14 := by
  rw [← (g2ToPsl4Equiv K).finrank_eq, finrank_g2Lie]

end G2OverField
end G2Chevalley

/-! ### Shared cascade element `X = E₃₀ + E₂₁` and orbit differential ranks (`7` vs `6`) -/

section CascadeRanks
variable (K : Type) [Field K] [CharP K 2]

/-- The shared negative cascade element `X = E₃₀ + E₂₁ = E_{-α₀₁₂} + E_{-α₁} ∈ sl₄(K)`
(equivalently `E_{-(1,0)} + E_{-(3,2)}` in `g₂`, matching `change_type.py`). -/
def cascadeX : SL4.sl4 K :=
  elemMat K (by decide : (3 : Fin 4) ≠ 0) + elemMat K (by decide : (2 : Fin 4) ≠ 1)

/-- The positive dual element `Y = E₀₃ + E₁₂ ∈ sl₄(K)` satisfying `[X, Y] = I₄`. -/
def cascadeY : SL4.sl4 K :=
  elemMat K (by decide : (0 : Fin 4) ≠ 3) + elemMat K (by decide : (1 : Fin 4) ≠ 2)

theorem cascadeX_rsq : (sl4RLie K).rsq (cascadeX K) = 0 := by
  apply Subtype.ext; ext i j
  let Xm : Matrix (Fin 4) (Fin 4) K :=
    Matrix.single (3 : Fin 4) (0 : Fin 4) (1 : K) + Matrix.single (2 : Fin 4) (1 : Fin 4) (1 : K)
  change (Xm * Xm) i j = 0
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Xm]

theorem cascadeX_bracket_cascadeY :
    (sl4RLie K).bracket (cascadeX K) (cascadeY K) = I4 K := by
  apply Subtype.ext; ext i j
  let Xm : Matrix (Fin 4) (Fin 4) K :=
    Matrix.single (3 : Fin 4) (0 : Fin 4) (1 : K) + Matrix.single (2 : Fin 4) (1 : Fin 4) (1 : K)
  let Ym : Matrix (Fin 4) (Fin 4) K :=
    Matrix.single (0 : Fin 4) (3 : Fin 4) (1 : K) + Matrix.single (1 : Fin 4) (2 : Fin 4) (1 : K)
  change (Xm * Ym + Ym * Xm) i j = (1 : Matrix (Fin 4) (Fin 4) K) i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Xm, Ym]

private theorem ad_cascadeX_apply (A : SL4.sl4 K) (i j : Fin 4) :
    ((sl4RLie K).bracket (cascadeX K) A).val i j =
      (if i = 3 then A.val 0 j else 0) + (if i = 2 then A.val 1 j else 0) +
      (if j = 0 then A.val i 3 else 0) + (if j = 1 then A.val i 2 else 0) := by
  let Xm : Matrix (Fin 4) (Fin 4) K :=
    Matrix.single (3 : Fin 4) (0 : Fin 4) (1 : K) + Matrix.single (2 : Fin 4) (1 : Fin 4) (1 : K)
  change (Xm * A.val + A.val * Xm) i j = _
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [Xm]

/-- The adjoint action `ad(X)` on `sl₄(K)` has rank `7` (`change_type.py`). -/
theorem finrank_range_ad_cascadeX_sl4 :
    Module.finrank K (LinearMap.range ((sl4RLie K).bracket (cascadeX K))) = 7 := by
  let coordsFun : SL4.sl4 K → Fin 7 → K := fun M k =>
    match k.val with
    | 0 => M.val 0 0
    | 1 => M.val 0 1
    | 2 => M.val 1 0
    | 3 => M.val 1 1
    | 4 => M.val 2 0
    | 5 => M.val 3 0
    | _ => M.val 3 1
  let coords : SL4.sl4 K →ₗ[K] (Fin 7 → K) :=
    { toFun := coordsFun
      map_add' := fun M N => by funext i; fin_cases i <;> rfl
      map_smul' := fun c M => by funext i; fin_cases i <;> rfl }
  let f : LinearMap.range ((sl4RLie K).bracket (cascadeX K)) →ₗ[K] (Fin 7 → K) :=
    coords.comp (LinearMap.range ((sl4RLie K).bracket (cascadeX K))).subtype
  have hker0 : ∀ A : SL4.sl4 K, coords ((sl4RLie K).bracket (cascadeX K) A) = 0 →
      (sl4RLie K).bracket (cascadeX K) A = 0 := by
    intro A hA
    apply Subtype.ext; ext i j
    have hc (k : Fin 7) : coordsFun ((sl4RLie K).bracket (cascadeX K) A) k = 0 := congrFun hA k
    have h00 : A.val 0 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 0
    have h01 : A.val 0 2 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 1
    have h10 : A.val 1 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 2
    have h11 : A.val 1 2 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 3
    have h20 : A.val 1 0 + A.val 2 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 4
    have h30 : A.val 0 0 + A.val 3 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 5
    have h31 : A.val 0 1 + A.val 3 2 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 6
    have h21 : A.val 1 1 + A.val 2 2 = 0 := by
      have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 + A.val 3 3 = 0 :=
        (Fin.sum_univ_four _).symm.trans A.prop
      calc
        A.val 1 1 + A.val 2 2
            = (A.val 0 0 + A.val 3 3) + (A.val 1 1 + A.val 2 2) := by rw [h30, zero_add]
        _ = A.val 0 0 + A.val 1 1 + A.val 2 2 + A.val 3 3 := by abel
        _ = 0 := htr
    rw [ad_cascadeX_apply]
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11, h20, h21, h30, h31]
  have hinj : Function.Injective f := by
    rintro ⟨M₁, ⟨A₁, rfl⟩⟩ ⟨M₂, ⟨A₂, rfl⟩⟩ h
    apply Subtype.ext
    apply (module_add_eq_zero (K := K)).mp
    rw [← map_add]
    apply hker0 (A₁ + A₂)
    rw [map_add, map_add]
    exact (module_add_eq_zero (K := K)).mpr h
  have hsurj : Function.Surjective f := by
    intro v
    let Mv : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 3 => v 0
        | 0, 2 => v 1
        | 1, 3 => v 2
        | 1, 2 => v 3
        | 1, 0 => v 4
        | 0, 0 => v 5
        | 1, 1 => v 5
        | 0, 1 => v 6
        | _, _ => 0
    let A : SL4.sl4 K := ⟨Mv, by
      rw [SL4.mem_sl4, Matrix.trace, Fin.sum_univ_four]
      change v 5 + v 5 + 0 + 0 = 0
      rw [CharTwo.twice K, zero_add, zero_add]⟩
    set B : SL4.sl4 K := (sl4RLie K).bracket (cascadeX K) A with hB
    have h0 : B.val 0 0 = v 0 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h1 : B.val 0 1 = v 1 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h2 : B.val 1 0 = v 2 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h3 : B.val 1 1 = v 3 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h4 : B.val 2 0 = v 4 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h5 : B.val 3 0 = v 5 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h6 : B.val 3 1 = v 6 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    refine ⟨⟨B, ⟨A, hB.symm⟩⟩, ?_⟩
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi]
  decide

/-- The adjoint action `ad(X)` on `psl₄(K)` has rank `6` (`change_type.py`), dropping by `1`
because `I₄ = [X, Y]` lies in the range on `sl₄(K)`. -/
theorem finrank_range_ad_cascadeX_psl4 :
    Module.finrank K (LinearMap.range ((psl4RLie K).bracket (projPsl4 K (cascadeX K)))) = 6 := by
  let coordsFun : SL4.sl4 K → Fin 6 → K := fun M k =>
    match k.val with
    | 0 => M.val 0 1
    | 1 => M.val 1 0
    | 2 => M.val 1 1 + M.val 3 3
    | 3 => M.val 2 0
    | 4 => M.val 3 0
    | _ => M.val 3 1
  let coordsSl4 : SL4.sl4 K →ₗ[K] (Fin 6 → K) :=
    { toFun := coordsFun
      map_add' := fun M N => by
        funext i; fin_cases i
        · rfl
        · rfl
        · change (M.val 1 1 + N.val 1 1) + (M.val 3 3 + N.val 3 3) =
            (M.val 1 1 + M.val 3 3) + (N.val 1 1 + N.val 3 3); abel
        · rfl
        · rfl
        · rfl
      map_smul' := fun c M => by
        funext i; fin_cases i
        · rfl
        · rfl
        · change c * M.val 1 1 + c * M.val 3 3 = c * (M.val 1 1 + M.val 3 3); rw [mul_add]
        · rfl
        · rfl
        · rfl }
  have hkillI4 : coordsSl4 (I4 K) = 0 := by
    funext i; fin_cases i
    · rfl
    · rfl
    · exact CharTwo.add_self_eq_zero (1 : K)
    · rfl
    · rfl
    · rfl
  let coords : psl4 K →ₗ[K] (Fin 6 → K) :=
    Submodule.liftQ (centerSpan K) coordsSl4 (by
      intro x hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      rw [LinearMap.mem_ker, map_smul, hkillI4, smul_zero])
  let f : LinearMap.range ((psl4RLie K).bracket (projPsl4 K (cascadeX K))) →ₗ[K] (Fin 6 → K) :=
    coords.comp (LinearMap.range ((psl4RLie K).bracket (projPsl4 K (cascadeX K)))).subtype
  have hker0 : ∀ A : SL4.sl4 K, coordsSl4 ((sl4RLie K).bracket (cascadeX K) A) = 0 →
      projPsl4 K ((sl4RLie K).bracket (cascadeX K) A) = 0 := by
    intro A hA
    have hc (k : Fin 6) : coordsFun ((sl4RLie K).bracket (cascadeX K) A) k = 0 := congrFun hA k
    have h01 : A.val 0 2 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 0
    have h10 : A.val 1 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 1
    have h1133 : A.val 1 2 + A.val 0 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 2
    have h12 : A.val 1 2 = A.val 0 3 := CharTwo.add_eq_zero.mp h1133
    have h20 : A.val 1 0 + A.val 2 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 3
    have h30 : A.val 0 0 + A.val 3 3 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 4
    have h31 : A.val 0 1 + A.val 3 2 = 0 := by simpa [coordsFun, ad_cascadeX_apply] using hc 5
    have h21 : A.val 1 1 + A.val 2 2 = 0 := by
      have htr : A.val 0 0 + A.val 1 1 + A.val 2 2 + A.val 3 3 = 0 :=
        (Fin.sum_univ_four _).symm.trans A.prop
      calc
        A.val 1 1 + A.val 2 2
            = (A.val 0 0 + A.val 3 3) + (A.val 1 1 + A.val 2 2) := by rw [h30, zero_add]
        _ = A.val 0 0 + A.val 1 1 + A.val 2 2 + A.val 3 3 := by abel
        _ = 0 := htr
    have hscalar : (sl4RLie K).bracket (cascadeX K) A = A.val 0 3 • I4 K := by
      apply Subtype.ext; ext i j
      rw [ad_cascadeX_apply]
      fin_cases i <;> fin_cases j <;> simp [I4, h01, h10, h12, h20, h21, h30, h31]
    rw [hscalar, map_smul, projPsl4_I4, smul_zero]
  have hinj : Function.Injective f := by
    rintro ⟨z₁, ⟨w₁, rfl⟩⟩ ⟨z₂, ⟨w₂, rfl⟩⟩ h
    obtain ⟨A₁, rfl⟩ := projPsl4_surjective K w₁
    obtain ⟨A₂, rfl⟩ := projPsl4_surjective K w₂
    apply Subtype.ext
    apply (module_add_eq_zero (K := K)).mp
    change (psl4RLie K).bracket (projPsl4 K (cascadeX K)) (projPsl4 K A₁) +
      (psl4RLie K).bracket (projPsl4 K (cascadeX K)) (projPsl4 K A₂) = 0
    rw [← (projPsl4 K).map_bracket, ← (projPsl4 K).map_bracket, ← map_add, ← map_add]
    apply hker0 (A₁ + A₂)
    rw [map_add, map_add]
    have h' : coords (projPsl4 K ((sl4RLie K).bracket (cascadeX K) A₁)) =
        coords (projPsl4 K ((sl4RLie K).bracket (cascadeX K) A₂)) := by
      simpa only [f, LinearMap.comp_apply, Submodule.coe_subtype, (projPsl4 K).map_bracket] using h
    exact (module_add_eq_zero (K := K)).mpr h'
  have hsurj : Function.Surjective f := by
    intro v
    let Mv : Matrix (Fin 4) (Fin 4) K :=
      Matrix.of fun i j =>
        match i.val, j.val with
        | 0, 2 => v 0
        | 1, 3 => v 1
        | 1, 2 => v 2
        | 1, 0 => v 3
        | 0, 0 => v 4
        | 1, 1 => v 4
        | 0, 1 => v 5
        | _, _ => 0
    let A : SL4.sl4 K := ⟨Mv, by
      rw [SL4.mem_sl4, Matrix.trace, Fin.sum_univ_four]
      change v 4 + v 4 + 0 + 0 = 0
      rw [CharTwo.twice K, zero_add, zero_add]⟩
    set B : SL4.sl4 K := (sl4RLie K).bracket (cascadeX K) A with hB
    have h0 : B.val 0 1 = v 0 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h1 : B.val 1 0 = v 1 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h2 : B.val 1 1 + B.val 3 3 = v 2 := by
      rw [hB, ad_cascadeX_apply, ad_cascadeX_apply]; simp [A, Mv]
    have h3 : B.val 2 0 = v 3 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h4 : B.val 3 0 = v 4 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    have h5 : B.val 3 1 = v 5 := by rw [hB, ad_cascadeX_apply]; simp [A, Mv]
    refine ⟨⟨(psl4RLie K).bracket (projPsl4 K (cascadeX K)) (projPsl4 K A),
      ⟨projPsl4 K A, rfl⟩⟩, ?_⟩
    have hq : coords ((psl4RLie K).bracket (projPsl4 K (cascadeX K)) (projPsl4 K A)) =
        coordsSl4 B := by
      rw [← (projPsl4 K).map_bracket, ← hB]; rfl
    change coords ((psl4RLie K).bracket (projPsl4 K (cascadeX K)) (projPsl4 K A)) = v
    rw [hq]
    funext k
    fin_cases k
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  rw [(LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).finrank_eq, Module.finrank_pi]
  decide

end CascadeRanks

end
end CharTwo.G2SL4
