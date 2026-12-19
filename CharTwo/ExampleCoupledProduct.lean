import CharTwo.GroupFunctorReductive
import CharTwo.InvariantOperators

/-!
# Product of two affine group schemes

Given two affine group schemes over a field `K` on coordinate algebras
`A₁` and `A₂`, their product on `A₁ ⊗[K] A₂` represents the product
functor of points on every commutative `K`-algebra. We record the
Hopf formulas, projections, product morphisms, finite type, and Lie
algebra splitting.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup Algebra.TensorProduct

variable {K A₁ A₂ B₁ B₂ R S : Type} [Field K]
  [CommRing A₁] [Algebra K A₁] [CommRing A₂] [Algebra K A₂]
  [CommRing B₁] [Algebra K B₁] [CommRing B₂] [Algebra K B₂]

def prodFunctor (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : GroupFunctor K where
  obj R _ _ := G₁.Point R × G₂.Point R
  group _ _ _ := inferInstance
  map u := MonoidHom.prodMap (Point.extend u) (Point.extend u)
  id _ _ _ _ := rfl
  comp _ _ _ := rfl

def prodChart (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    (R : Type) [CommRing R] [Algebra K R] :
    (A₁ ⊗[K] A₂ →ₐ[K] R) ≃ G₁.Point R × G₂.Point R where
  toFun f := (⟨f.comp includeLeft⟩, ⟨f.comp includeRight⟩)
  invFun p := productMap p.1.eval p.2.eval
  left_inv f := AlgHom.ext fun t => by
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      change productMap (f.comp includeLeft) (f.comp includeRight) (a ⊗ₜ[K] b) = f (a ⊗ₜ[K] b)
      rw [productMap_apply_tmul, AlgHom.comp_apply, AlgHom.comp_apply, includeLeft_apply,
        includeRight_apply, ← map_mul, tmul_mul_tmul, mul_one, one_mul]
  right_inv p := Prod.ext (Point.ext (AlgHom.ext fun a => by
    rw [AlgHom.comp_apply, includeLeft_apply, productMap_apply_tmul, map_one, mul_one]))
    (Point.ext (AlgHom.ext fun b => by
    rw [AlgHom.comp_apply, includeRight_apply, productMap_apply_tmul, map_one, one_mul]))

def prodCoordinates (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    (prodFunctor G₁ G₂).Coordinates (A₁ ⊗[K] A₂) where
  chart := prodChart G₁ G₂
  natural _ _ := rfl

def prodGroup (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : AffineGroup K (A₁ ⊗[K] A₂) :=
  (prodCoordinates G₁ G₂).groupScheme

def prodPoints (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    (R : Type) [CommRing R] [Algebra K R] :
    (prodGroup G₁ G₂).Point R ≃* G₁.Point R × G₂.Point R :=
  (prodCoordinates G₁ G₂).points R

theorem prodPoints_eval_tmul (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    [CommRing R] [Algebra K R] (p : (prodGroup G₁ G₂).Point R) (a : A₁) (b : A₂) :
    p.eval (a ⊗ₜ[K] b) = (prodPoints G₁ G₂ R p).1.eval a * (prodPoints G₁ G₂ R p).2.eval b := by
  have he := congrArg (fun f : A₁ ⊗[K] A₂ →ₐ[K] R => f (a ⊗ₜ[K] b))
    ((prodChart G₁ G₂ R).symm_apply_apply p.eval)
  exact he.symm.trans (productMap_apply_tmul _ _ a b)

theorem prodPoints_symm_eval_tmul (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    [CommRing R] [Algebra K R] (x : G₁.Point R) (y : G₂.Point R) (a : A₁) (b : A₂) :
    ((prodPoints G₁ G₂ R).symm (x, y)).eval (a ⊗ₜ[K] b) = x.eval a * y.eval b :=
  productMap_apply_tmul x.eval y.eval a b

@[simp] theorem prodGroup_counit_tmul (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    (a : A₁) (b : A₂) :
    (prodGroup G₁ G₂).ε (a ⊗ₜ[K] b) = G₁.ε a * G₂.ε b := by
  change ((prodPoints G₁ G₂ K).symm (1, 1)).eval (a ⊗ₜ[K] b) = _
  rw [prodPoints_symm_eval_tmul]
  rfl

theorem prodGroup_sigma (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    (prodGroup G₁ G₂).σ = Algebra.TensorProduct.map G₁.σ G₂.σ := by
  apply (prodChart G₁ G₂ (A₁ ⊗[K] A₂)).injective
  have hi : prodChart G₁ G₂ (A₁ ⊗[K] A₂) (prodGroup G₁ G₂).σ =
      (prodChart G₁ G₂ (A₁ ⊗[K] A₂) (AlgHom.id K (A₁ ⊗[K] A₂)))⁻¹ := by
    change (prodCoordinates G₁ G₂).chart _ ((prodCoordinates G₁ G₂).inverse) = _
    rw [GroupFunctor.Coordinates.inverse, Equiv.apply_symm_apply]
    rfl
  rw [hi]
  apply Prod.ext <;> apply Point.ext <;> apply AlgHom.ext <;> intro x
  · change (includeLeft (R := K) (S := K) (A := A₁) (B := A₂)).comp G₁.σ x =
      ((Algebra.TensorProduct.map G₁.σ G₂.σ).comp includeLeft) x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, includeLeft_apply, includeLeft_apply,
      Algebra.TensorProduct.map_tmul, map_one]
  · change (includeRight (R := K) (A := A₁) (B := A₂)).comp G₂.σ x =
      ((Algebra.TensorProduct.map G₁.σ G₂.σ).comp includeRight) x
    rw [AlgHom.comp_apply, AlgHom.comp_apply, includeRight_apply, includeRight_apply,
      Algebra.TensorProduct.map_tmul, map_one]

@[simp] theorem prodGroup_sigma_tmul (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    (a : A₁) (b : A₂) :
    (prodGroup G₁ G₂).σ (a ⊗ₜ[K] b) = G₁.σ a ⊗ₜ[K] G₂.σ b := by
  rw [prodGroup_sigma, Algebra.TensorProduct.map_tmul]

def fstHom (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : (prodGroup G₁ G₂).Hom G₁ where
  pull := includeLeft
  product x y := congrArg Prod.fst (map_mul (prodPoints G₁ G₂ _) x y)

def sndHom (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) : (prodGroup G₁ G₂).Hom G₂ where
  pull := includeRight
  product x y := congrArg Prod.snd (map_mul (prodPoints G₁ G₂ _) x y)

@[simp] theorem fstHom_point (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    [CommRing R] [Algebra K R] (p : (prodGroup G₁ G₂).Point R) :
    (fstHom G₁ G₂).point p = (prodPoints G₁ G₂ R p).1 := rfl

@[simp] theorem sndHom_point (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    [CommRing R] [Algebra K R] (p : (prodGroup G₁ G₂).Point R) :
    (sndHom G₁ G₂).point p = (prodPoints G₁ G₂ R p).2 := rfl

theorem prodGroup_delta_left (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) (a : A₁) :
    (prodGroup G₁ G₂).Δ (a ⊗ₜ[K] (1 : A₂)) =
      Algebra.TensorProduct.map (includeLeft (R := K) (S := K) (A := A₁) (B := A₂))
        (includeLeft (R := K) (S := K) (A := A₁) (B := A₂)) (G₁.Δ a) :=
  (fstHom G₁ G₂).comul a

theorem prodGroup_delta_right (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) (b : A₂) :
    (prodGroup G₁ G₂).Δ ((1 : A₁) ⊗ₜ[K] b) =
      Algebra.TensorProduct.map (includeRight (R := K) (A := A₁) (B := A₂))
        (includeRight (R := K) (A := A₁) (B := A₂)) (G₂.Δ b) :=
  (sndHom G₁ G₂).comul b

def prodHom {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
    {H₁ : AffineGroup K B₁} {H₂ : AffineGroup K B₂}
    (f₁ : G₁.Hom H₁) (f₂ : G₂.Hom H₂) : (prodGroup G₁ G₂).Hom (prodGroup H₁ H₂) where
  pull := Algebra.TensorProduct.map f₁.pull f₂.pull
  product {R _ _} x y := by
    apply (prodPoints H₁ H₂ R).injective
    rw [map_mul]
    have step (z : (prodGroup G₁ G₂).Point R) :
        prodPoints H₁ H₂ R ⟨z.eval.comp (Algebra.TensorProduct.map f₁.pull f₂.pull)⟩ =
          (f₁.point (prodPoints G₁ G₂ R z).1, f₂.point (prodPoints G₁ G₂ R z).2) := by
      apply Prod.ext
      · apply Point.ext
        apply AlgHom.ext
        intro b
        change z.eval (Algebra.TensorProduct.map f₁.pull f₂.pull (b ⊗ₜ[K] (1 : B₂))) =
          z.eval (f₁.pull b ⊗ₜ[K] (1 : A₂))
        rw [Algebra.TensorProduct.map_tmul, map_one]
      · apply Point.ext
        apply AlgHom.ext
        intro b
        change z.eval (Algebra.TensorProduct.map f₁.pull f₂.pull ((1 : B₁) ⊗ₜ[K] b)) =
          z.eval ((1 : A₁) ⊗ₜ[K] f₂.pull b)
        rw [Algebra.TensorProduct.map_tmul, map_one]
    rw [step, step, step, map_mul, Prod.fst_mul, Prod.snd_mul, map_mul, map_mul]
    rfl

theorem prodHom_point {G₁ : AffineGroup K A₁} {G₂ : AffineGroup K A₂}
    {H₁ : AffineGroup K B₁} {H₂ : AffineGroup K B₂}
    (f₁ : G₁.Hom H₁) (f₂ : G₂.Hom H₂) [CommRing R] [Algebra K R]
    (x : (prodGroup G₁ G₂).Point R) :
    prodPoints H₁ H₂ R ((prodHom f₁ f₂).point x) =
      (f₁.point (prodPoints G₁ G₂ R x).1, f₂.point (prodPoints G₁ G₂ R x).2) := by
  apply Prod.ext <;> apply Point.ext <;> apply AlgHom.ext <;> intro b
  · change x.eval (Algebra.TensorProduct.map f₁.pull f₂.pull (b ⊗ₜ[K] (1 : B₂))) =
      x.eval (f₁.pull b ⊗ₜ[K] (1 : A₂))
    rw [Algebra.TensorProduct.map_tmul, map_one]
  · change x.eval (Algebra.TensorProduct.map f₁.pull f₂.pull ((1 : B₁) ⊗ₜ[K] b)) =
      x.eval ((1 : A₁) ⊗ₜ[K] f₂.pull b)
    rw [Algebra.TensorProduct.map_tmul, map_one]

theorem prodFiniteType [Algebra.FiniteType K A₁] [Algebra.FiniteType K A₂] :
    Algebra.FiniteType K (A₁ ⊗[K] A₂) :=
  Algebra.FiniteType.trans (R := K) (S := A₁) (A := A₁ ⊗[K] A₂)
    inferInstance (Algebra.FiniteType.baseChange (R := K) (A := A₂) A₁)

/-- The Lie algebra of a product group splits as the product of the factor Lie algebras. -/
def prodLie (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂) :
    (prodGroup G₁ G₂).lie ≃ₗ[K] G₁.lie × G₂.lie where
  toFun z := ((fstHom G₁ G₂).tangent z, (sndHom G₁ G₂).tangent z)
  map_add' _ _ := by simp [map_add]
  map_smul' _ _ := by simp [map_smul]
  invFun p := ⟨Dual.ofLin (prodGroup G₁ G₂)
      ((LinearMap.mul' K K).comp (TensorProduct.map p.1.val.lin G₂.ε.toLinearMap) +
       (LinearMap.mul' K K).comp (TensorProduct.map G₁.ε.toLinearMap p.2.val.lin)), by
    rw [mem_lie]
    have h1 := (mem_lie p.1.val).mp p.1.prop
    have h2 := (mem_lie p.2.val).mp p.2.prop
    intro x y
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => simp only [add_mul, map_add, ha, hb]; ring
    | tmul a₁ a₂ =>
      induction y using TensorProduct.inductionOn with
      | add c d hc hd => simp only [mul_add, map_add, hc, hd]; ring
      | tmul b₁ b₂ =>
        rw [tmul_mul_tmul]
        change p.1.val.lin (a₁ * b₁) * G₂.ε (a₂ * b₂) +
            G₁.ε (a₁ * b₁) * p.2.val.lin (a₂ * b₂) =
          (prodGroup G₁ G₂).ε (a₁ ⊗ₜ a₂) *
            (p.1.val.lin b₁ * G₂.ε b₂ + G₁.ε b₁ * p.2.val.lin b₂) +
          (prodGroup G₁ G₂).ε (b₁ ⊗ₜ b₂) *
            (p.1.val.lin a₁ * G₂.ε a₂ + G₁.ε a₁ * p.2.val.lin a₂)
        rw [h1, h2, map_mul, map_mul, prodGroup_counit_tmul, prodGroup_counit_tmul]
        ring⟩
  left_inv z := by
    apply Subtype.ext
    apply Dual.ext
    intro t
    have hz := (mem_lie z.val).mp z.prop
    induction t using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a b =>
      change z.val.lin (a ⊗ₜ (1 : A₂)) * G₂.ε b + G₁.ε a * z.val.lin ((1 : A₁) ⊗ₜ b) =
        z.val.lin (a ⊗ₜ b)
      have hmul : a ⊗ₜ[K] b = (a ⊗ₜ[K] (1 : A₂)) * ((1 : A₁) ⊗ₜ[K] b) := by
        rw [tmul_mul_tmul, mul_one, one_mul]
      rw [hmul, hz, prodGroup_counit_tmul, prodGroup_counit_tmul, map_one, map_one, mul_one,
        one_mul, add_comm, mul_comm (G₂.ε b)]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> apply Dual.ext <;> intro x
    · change p.1.val.lin x * G₂.ε 1 + G₁.ε x * p.2.val.lin 1 = p.1.val.lin x
      have h2 := (mem_lie p.2.val).mp p.2.prop 1 1
      rw [mul_one, map_one G₂.ε, one_mul] at h2
      have h20 : p.2.val.lin 1 = 0 := by
        have := congrArg (· - p.2.val.lin 1) h2
        simpa using this.symm
      rw [map_one G₂.ε, mul_one, h20, mul_zero, add_zero]
    · change p.1.val.lin 1 * G₂.ε x + G₁.ε 1 * p.2.val.lin x = p.2.val.lin x
      have h1 := (mem_lie p.1.val).mp p.1.prop 1 1
      rw [mul_one, map_one G₁.ε, one_mul] at h1
      have h10 : p.1.val.lin 1 = 0 := by
        have := congrArg (· - p.1.val.lin 1) h1
        simpa using this.symm
      rw [map_one G₁.ε, one_mul, h10, zero_mul, zero_add]

theorem prodLie_finrank (G₁ : AffineGroup K A₁) (G₂ : AffineGroup K A₂)
    [Module.Finite K G₁.lie] [Module.Finite K G₂.lie] :
    Module.finrank K (prodGroup G₁ G₂).lie =
      Module.finrank K G₁.lie + Module.finrank K G₂.lie :=
  (prodLie G₁ G₂).finrank_eq.trans (Module.finrank_prod)

end
end CharTwo.Coupled
