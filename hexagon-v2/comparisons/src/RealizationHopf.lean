import CharTwo.PointSeparation

/-! # A Hopf algebra on a separating algebra of functions on a group

Multiplication and inversion on the abstract group are the only input
maps. The Hopf identities are tested on pairs and triples of evaluations.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Construction.Hopf
open CharTwo Algebra.TensorProduct
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {L A B C I J : Type} [Field L] [CommRing A] [Algebra L A] [CommRing B] [Algebra L B]
  [CommRing C] [Algebra L C]

def Tests (f : I → A →ₐ[L] L) : Prop := ∀ ⦃a b⦄, (∀ i, f i a = f i b) → a = b

theorem Tests.prod {f : I → A →ₐ[L] L} {g : J → B →ₐ[L] L} (hf : Tests f) (hg : Tests g) :
    Tests (fun z : I × J => productMap (f z.1) (g z.2)) := by
  intro t u he
  apply slice_ext
  intro p
  apply hg
  intro j
  have h (i : I) (s : A ⊗[L] B) :
      f i (Bar.FiniteGroup.slice (g j).toLinearMap s) = productMap (f i) (g j) s := by
    induction s using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
    | tmul x y =>
      rw [Bar.FiniteGroup.slice_simple,map_smul,smul_eq_mul,mul_comm,productMap_apply_tmul];rfl
  change (g j).toLinearMap (slice p t) = (g j).toLinearMap (slice p u)
  rw [← slice_exchange,← slice_exchange]
  exact congrArg p (hf (fun i => by rw [h,h];exact he (i,j)))

theorem product_assoc (f : A →ₐ[L] L) (g : B →ₐ[L] L) (h : C →ₐ[L] L)
    (t : (A ⊗[L] B) ⊗[L] C) :
    productMap f (productMap g h) (Algebra.TensorProduct.assoc L L L A B C t) =
      productMap (productMap f g) h t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul x y =>
    induction x using TensorProduct.inductionOn with
    | add a b ha hb => rw [TensorProduct.add_tmul,map_add,map_add,ha,hb,map_add]
    | tmul a b => simp only [assoc_tmul,productMap_apply_tmul,mul_assoc]

theorem product_map {D : Type} [CommRing D] [Algebra L D]
    (f : B →ₐ[L] L) (g : D →ₐ[L] L) (p : A →ₐ[L] B) (q : C →ₐ[L] D) (t : A ⊗[L] C) :
    productMap f g (Algebra.TensorProduct.map p q t) = productMap (f.comp p) (g.comp q) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul a b => rw [map_tmul,productMap_apply_tmul,productMap_apply_tmul];rfl

theorem product_comp (f : C →ₐ[L] L) (p : A →ₐ[L] C) (q : B →ₐ[L] C) (t : A ⊗[L] B) :
    f (productMap p q t) = productMap (f.comp p) (f.comp q) t := by
  induction t using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add]
  | tmul a b => rw [productMap_apply_tmul,map_mul,productMap_apply_tmul];rfl

variable {Γ : Type} [Group Γ] (f : Γ → A →ₐ[L] L) (hf : Tests f)
  (δ : A →ₐ[L] A ⊗[L] A) (s : A →ₐ[L] A)
  (hm : ∀ x y a, productMap (f x) (f y) (δ a) = f (x*y) a)
  (hi : ∀ x a, f x (s a) = f x⁻¹ a)

def scheme (hf : Tests f) (hm : ∀ x y a, productMap (f x) (f y) (δ a) = f (x*y) a)
    (hi : ∀ x a, f x (s a) = f x⁻¹ a) : AffineGroup L A where
  Δ := δ
  ε := f 1
  σ := s
  coassoc a := by
    apply hf.prod (hf.prod hf)
    rintro ⟨x,y,z⟩
    dsimp only
    rw [product_assoc,product_map,product_map,
      show (productMap (f x) (f y)).comp δ = f (x*y) from AlgHom.ext (hm x y),
      show (productMap (f y) (f z)).comp δ = f (y*z) from AlgHom.ext (hm y z),
      AlgHom.comp_id,AlgHom.comp_id,hm,hm,mul_assoc]
  counit_left a := by
    apply hf
    intro x
    rw [product_comp,AlgHom.comp_id,
      show (f x).comp ((Algebra.ofId L A).comp (f 1)) = f 1 from
        AlgHom.ext (fun b => (f x).commutes (f 1 b)),hm,one_mul]
  counit_right a := by
    apply hf
    intro x
    rw [product_comp,AlgHom.comp_id,
      show (f x).comp ((Algebra.ofId L A).comp (f 1)) = f 1 from
        AlgHom.ext (fun b => (f x).commutes (f 1 b)),hm,mul_one]
  antipode a := by
    apply hf
    intro x
    rw [product_comp,AlgHom.comp_id,show (f x).comp s = f x⁻¹ from AlgHom.ext (hi x),
      hm,inv_mul_cancel,AlgHom.commutes,Algebra.algebraMap_self_apply]

def points (hf : Tests f) (hm : ∀ x y a, productMap (f x) (f y) (δ a) = f (x*y) a)
    (hi : ∀ x a, f x (s a) = f x⁻¹ a) : Γ →* (scheme f δ s hf hm hi).Point L where
  toFun x := ⟨f x⟩
  map_one' := AffineGroup.Point.ext (AlgHom.ext fun _ => rfl)
  map_mul' x y := AffineGroup.Point.ext (AlgHom.ext fun a => (hm x y a).symm)

#print axioms scheme
#print axioms points
end PhaseTwo.Manuscript.Forms.Construction.Hopf
