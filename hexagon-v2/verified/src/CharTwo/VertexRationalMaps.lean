import CharTwo.VertexGradedRational
import CharTwo.TheoremB

/-!
# Morphisms of rational modules on arbitrary test rings

For a coaction, evaluating its coordinate factor gives a group action
on every extension of scalars, including those with nilpotents. The
coaction criterion for a morphism is equivalent to the test ring
criterion, and for a group with dense rational points both agree with
the ground field criterion.
-/
namespace CharTwo.AffineGroup.Representation
open scoped TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A M N S : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    [CommRing S] [Algebra K S] {G : AffineGroup K A}

/-- Specialize a coefficient tensor and place the scalar first. -/
def specialize (f : A →ₗ[K] S) : M ⊗[K] A →ₗ[K] S ⊗[K] M :=
  (TensorProduct.comm K M S).toLinearMap.comp (TensorProduct.map LinearMap.id f)

theorem specialize_tmul (f : A →ₗ[K] S) (m : M) (a : A) :
    specialize f (m ⊗ₜ[K] a) = f a ⊗ₜ[K] m := rfl

def evaluate (V : G.Representation M) (g : G.Point S) : Module.End S (S ⊗[K] M) :=
  LinearMap.liftBaseChange S ((specialize g.eval.toLinearMap).comp V.coact)

theorem evaluate_tmul (V : G.Representation M) (g : G.Point S) (s : S) (x : M) :
    evaluate V g (s ⊗ₜ[K] x) = s • specialize g.eval.toLinearMap (V.coact x) :=
  LinearMap.liftBaseChange_tmul _ _ _ _

theorem evaluate_one (V : G.Representation M) :
    evaluate V (1 : G.Point S) = LinearMap.id := by
  have h (t : M ⊗[K] A) : specialize (1 : G.Point S).eval.toLinearMap t =
      (1 : S) ⊗ₜ[K] Bar.FiniteGroup.slice G.ε.toLinearMap t := by
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => rw [map_add,ht,hr,map_add,TensorProduct.tmul_add]
    | tmul x a =>
      rw [specialize_tmul,Bar.FiniteGroup.slice_simple,TensorProduct.tmul_smul]
      change (1 : G.Point S).eval a ⊗ₜ[K] x = G.ε a • ((1 : S) ⊗ₜ[K] x)
      rw [Point.one_eval,TensorProduct.smul_tmul',Algebra.smul_def,mul_one]
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  rw [evaluate_tmul,h,V.counit,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  rfl

theorem evaluate_mul (V : G.Representation M) (g h : G.Point S) :
    evaluate V (g*h) = (evaluate V g).comp (evaluate V h) := by
  let L := LinearMap.liftBaseChange S (specialize g.eval.toLinearMap (M := M))
  have h₁ (t : M ⊗[K] A) : evaluate V g (specialize h.eval.toLinearMap t) =
      L (specialize h.eval.toLinearMap (TensorProduct.map V.coact LinearMap.id t)) := by
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => simp only [map_add,ht,hr]
    | tmul x a =>
      rw [specialize_tmul,evaluate_tmul,TensorProduct.map_tmul,specialize_tmul]
      exact (LinearMap.liftBaseChange_tmul _ _ _ _).symm
  have h₂ (t : M ⊗[K] A) : L (specialize h.eval.toLinearMap
      ((TensorProduct.assoc K M A A).symm (TensorProduct.map LinearMap.id G.Δ.toLinearMap t))) =
      specialize (g*h).eval.toLinearMap t := by
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => simp only [map_add,ht,hr]
    | tmul x a =>
      rw [specialize_tmul,TensorProduct.map_tmul]
      change L (specialize _ ((TensorProduct.assoc K M A A).symm (x ⊗ₜ[K] G.Δ a))) =
        (g*h).eval a ⊗ₜ[K] x
      rw [Point.mul_eval]
      generalize G.Δ a = t
      induction t using TensorProduct.inductionOn with
      | add t r ht hr => simp only [TensorProduct.tmul_add,map_add,ht,hr,TensorProduct.add_tmul]
      | tmul a b =>
        rw [TensorProduct.assoc_symm_tmul,specialize_tmul,Algebra.TensorProduct.productMap_apply_tmul]
        unfold L
        rw [LinearMap.liftBaseChange_tmul,specialize_tmul,TensorProduct.smul_tmul',smul_eq_mul]
        exact congrArg (· ⊗ₜ[K] x) (mul_comm (h.eval b) (g.eval a))
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  rw [LinearMap.comp_apply,evaluate_tmul,evaluate_tmul,map_smul,h₁,V.coassoc,h₂]

/-- The action of the group of S-points is S-linear. -/
def onTest (V : G.Representation M) (S : Type) [CommRing S] [Algebra K S] :
    G.Point S →* Module.End S (S ⊗[K] M) where
  toFun := evaluate V
  map_one' := evaluate_one V
  map_mul' := evaluate_mul V

theorem onTest_tmul (V : G.Representation M) (g : G.Point S) (s : S) (x : M) :
    onTest V S g (s ⊗ₜ[K] x) = s • specialize g.eval.toLinearMap (V.coact x) :=
  evaluate_tmul V g s x

def TestMap (V : G.Representation M) (W : G.Representation N) (f : M →ₗ[K] N) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S) (x : S ⊗[K] M),
    onTest W S g (f.baseChange S x) = f.baseChange S (onTest V S g x)

theorem intertwines_test (V : G.Representation M) (W : G.Representation N) (f : M →ₗ[K] N) :
    V.Intertwines W f ↔ TestMap V W f := by
  constructor
  · intro h S _ _ g x
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add,hx,hy]
    | tmul s m =>
      rw [LinearMap.baseChange_tmul,onTest_tmul,onTest_tmul,h,map_smul]
      apply congrArg (s • ·)
      generalize V.coact m = t
      induction t using TensorProduct.inductionOn with
      | add t r ht hr => simp only [map_add,ht,hr]
      | tmul n a => rw [TensorProduct.map_tmul,specialize_tmul,specialize_tmul,LinearMap.baseChange_tmul]; rfl
  intro h m
  have e := h A G.generic (1 ⊗ₜ[K] m)
  rw [LinearMap.baseChange_tmul,onTest_tmul,onTest_tmul,one_smul,one_smul] at e
  have hc (P : Type) [AddCommGroup P] [Module K P] (t : P ⊗[K] A) :
      specialize G.generic.eval.toLinearMap t = TensorProduct.comm K P A t := by
    induction t using TensorProduct.inductionOn with
    | add t r ht hr => rw [map_add,ht,hr,map_add]
    | tmul n a => rfl
  rw [hc,hc] at e
  apply (TensorProduct.comm K N A).injective
  rw [e]
  generalize V.coact m = t
  induction t using TensorProduct.inductionOn with
  | add t r ht hr => simp only [map_add,ht,hr]
  | tmul n a => rfl

theorem intertwines_points (hd : G.separating) (V : G.Representation M) (W : G.Representation N)
    (f : M →ₗ[K] N) : V.Intertwines W f ↔ ∀ g x, onPoints W g (f x) = f (onPoints V g x) := by
  constructor
  · intro h g x
    exact (Bar.FiniteGroup.intertwines_all _ _ _).mp h (G.pointDual g) x
  intro h x
  apply hd.tensor
  intro g
  rw [Bar.FiniteGroup.slice_map]
  exact h g x

theorem restrict_points (hd : G.separating) (V : G.Representation M)
    (f : N →ₗ[K] M) (hf : Function.Injective f) (π : Symbol.Action K (G.Point K) N)
    (hπ : ∀ g x, onPoints V g (f x) = f (π g x)) :
    ∃! Y : G.Representation N, Y.Intertwines V f ∧ onPoints Y = π := by
  have hs : Symbol.Weights.Stable (onPoints V) f.range := by
    rintro g _ ⟨x,rfl⟩
    exact ⟨π g x,(hπ g x).symm⟩
  obtain ⟨Y,hY⟩ := induce V f hf (fun u x =>
    stable_of_points hd V f.range hs (LinearMap.mem_range_self f x) u)
  have e : onPoints Y = π := by
    ext g x
    exact hf (((intertwines_points hd _ _ _).mp hY g x).symm.trans (hπ g x))
  refine ⟨Y,⟨hY,e⟩,fun Z hZ => equals_on_points hd ?_⟩
  intro g x
  rw [hZ.2,e]

end
end CharTwo.AffineGroup.Representation
