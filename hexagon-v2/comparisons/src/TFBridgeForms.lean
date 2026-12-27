import PhaseTwo.ManuscriptEarlyFormsPair
import CharTwo.VertexStagePair

/-!
# Invariant forms on the test modules of the release

Use the given coactions, their evaluation on tensor products, and the
release pairing. The tensor-to-dual map is linear over the test ring.
-/

noncomputable section
namespace PhaseTwo.Manuscript.Forms.Test
open CharTwo CharTwo.AffineGroup CharTwo.Canonical.Stage
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {K A M N : Type} [Field K] [CommRing A] [Algebra K A]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {H : AffineGroup K A} {V : H.Representation M} {W : H.Representation N}
  (S : Type) [CommRing S] [Algebra K S]

/-- Extend a bilinear map in both variables using the existing rational dual pairing. -/
def bilinear (Q : M →ₗ[K] Module.Dual K N) :
    S ⊗[K] M →ₗ[S] Module.Dual S (S ⊗[K] N) :=
  (LinearMap.liftBaseChangeEquiv S).toLinearMap.comp
    ((extend S).comp (Q.baseChange S))

theorem bilinear_apply (Q : M →ₗ[K] Module.Dual K N) (x : S ⊗[K] M) :
    bilinear S Q x = pairing (Q.baseChange S x) := rfl

theorem bilinear_tmul (Q : M →ₗ[K] Module.Dual K N) (s t : S) (x : M) (y : N) :
    bilinear S Q (s ⊗ₜ[K] x) (t ⊗ₜ[K] y) = s * t * algebraMap K S (Q x y) := by
  rw [bilinear_apply,LinearMap.baseChange_tmul,pairing,LinearMap.liftBaseChange_tmul,
    extend_tmul,smul_eq_mul,Algebra.smul_def (Q x y)]
  ac_rfl

/-- The extension is determined already on vectors with scalar one. -/
theorem ext_one {P Q : S ⊗[K] M →ₗ[S] Module.Dual S (S ⊗[K] N)}
    (h : ∀ x y, P (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y) = Q (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y)) :
    P = Q := by
  apply TensorProduct.AlgebraTensorModule.ext
  intro s x
  apply TensorProduct.AlgebraTensorModule.ext
  intro t y
  rw [show s ⊗ₜ[K] x = s • ((1 : S) ⊗ₜ[K] x) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
    show t ⊗ₜ[K] y = t • ((1 : S) ⊗ₜ[K] y) by rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
    map_smul P,map_smul Q,LinearMap.smul_apply,LinearMap.smul_apply,map_smul,map_smul,h]

theorem unique (Q : M →ₗ[K] Module.Dual K N)
    (P : S ⊗[K] M →ₗ[S] Module.Dual S (S ⊗[K] N))
    (h : ∀ x y, P (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y) = algebraMap K S (Q x y)) :
    P = bilinear S Q := by
  apply ext_one
  intro x y
  rw [h,bilinear_tmul,one_mul,one_mul]

theorem natural {T : Type} [CommRing T] [Algebra K T] (f : S →ₐ[K] T)
    (Q : M →ₗ[K] Module.Dual K N) (x : S ⊗[K] M) (y : S ⊗[K] N) :
    f (bilinear S Q x y) =
      bilinear T Q (TensorProduct.map f.toLinearMap LinearMap.id x)
        (TensorProduct.map f.toLinearMap LinearMap.id y) := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,LinearMap.add_apply,ha,hb]
  | tmul s x =>
    induction y using TensorProduct.inductionOn with
    | add a b ha hb => simp only [map_add,ha,hb]
    | tmul t y =>
      rw [TensorProduct.map_tmul,TensorProduct.map_tmul,bilinear_tmul,bilinear_tmul,
        map_mul,map_mul,f.commutes]
      rfl

theorem linear_natural {T : Type} [CommRing T] [Algebra K T] (f : S →ₐ[K] T)
    (l : Module.Dual K M) (x : S ⊗[K] M) :
    f (Representation.scalar S l x) =
      Representation.scalar T l (TensorProduct.map f.toLinearMap LinearMap.id x) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,hx,hy,map_add,map_add]
  | tmul s v =>
    rw [TensorProduct.map_tmul,Representation.scalar_tmul,Representation.scalar_tmul,
      Algebra.smul_def,Algebra.smul_def,map_mul,f.commutes]
    rfl

/-- Even for an infinite-dimensional rational module, a fixed linear functional
extends to a fixed functional on every test algebra. -/
theorem linear_invariant (sep : H.separating) {l : Module.Dual K M}
    (h : ∀ (g : H.Point K) x, l (V.onPoints g x) = l x)
    (g : H.Point S) (x : S ⊗[K] M) :
    Representation.scalar S l (V.onTest S g x) = Representation.scalar S l x := by
  induction x using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add,ha,hb]
  | tmul s x =>
    have he : V.coeff l x = algebraMap K A (l x) := by
      apply sep
      intro p
      rw [p.eval.commutes]
      exact (V.coeff_eval l (H.pointDual p) x).trans (h p x)
    rw [show s ⊗ₜ[K] x = s • ((1 : S) ⊗ₜ[K] x) by
          rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one],
        map_smul,map_smul,map_smul,← V.coeff_test,he,g.eval.commutes,
        Representation.scalar_tmul,Algebra.smul_def (l x),mul_one]

variable {Q : M →ₗ[K] Module.Dual K N}

theorem dual_test [Module.Finite K N] (sep : H.separating)
    (h : ∀ (p : H.Point K) x y, Q (V.onPoints p x) (W.onPoints p y) = Q x y) :
    V.TestMap (contra sep W) Q := by
  apply CharTwo.Canonical.Stage.test sep
  intro p x
  apply LinearMap.ext
  intro y
  have e := h p x (W.onPoints p⁻¹ y)
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self] at e
  rw [contra_point,e]

/-- Specializing the actual coactions avoids a finiteness assumption
on either argument. Separation is required only on the group over K. -/
theorem invariant (sep : H.separating)
    (h : ∀ (p : H.Point K) x y, Q (V.onPoints p x) (W.onPoints p y) = Q x y)
    (g : H.Point S) (x : S ⊗[K] M) (y : S ⊗[K] N) :
    bilinear S Q (V.onTest S g x) (W.onTest S g y) = bilinear S Q x y := by
  have spec {R : Type} [CommRing R] [Algebra K R] (p : H.Point R) (m : M) (n : N) :
      p.eval (bilinear A Q (V.onTest A H.generic (1 ⊗ₜ[K] m))
        (W.onTest A H.generic (1 ⊗ₜ[K] n))) =
        bilinear R Q (V.onTest R p (1 ⊗ₜ[K] m)) (W.onTest R p (1 ⊗ₜ[K] n)) := by
    rw [natural,V.onTest_natural,W.onTest_natural,extend_generic,
      TensorProduct.map_tmul,TensorProduct.map_tmul,AlgHom.toLinearMap_apply,map_one]
    rfl
  have ground (m : M) (n : N) :
      bilinear A Q (V.onTest A H.generic (1 ⊗ₜ[K] m)) (W.onTest A H.generic (1 ⊗ₜ[K] n)) =
        algebraMap K A (Q m n) := by
    apply sep
    intro p
    have hb : base K p = p := Point.ext (AlgHom.ext fun _ => Algebra.algebraMap_self_apply _)
    rw [spec,p.eval.commutes,← hb,V.onTest_base,W.onTest_base,bilinear_tmul,h,one_mul,one_mul]
  have eq : (bilinear S Q).compl₁₂ (V.onTest S g) (W.onTest S g) = bilinear S Q := by
    apply ext_one
    intro m n
    rw [LinearMap.compl₁₂_apply,← spec,ground,g.eval.commutes,bilinear_tmul,one_mul,one_mul]
  exact LinearMap.congr_fun (LinearMap.congr_fun eq x) y

theorem invariant_iff (sep : H.separating) :
    (∀ (p : H.Point K) x y, Q (V.onPoints p x) (W.onPoints p y) = Q x y) ↔
      ∀ (T : Type) [CommRing T] [Algebra K T] (p : H.Point T) x y,
        bilinear T Q (V.onTest T p x) (W.onTest T p y) = bilinear T Q x y := by
  refine ⟨fun h T _ _ => invariant T sep h,?_⟩
  intro h p x y
  have e := h K (base K p) (1 ⊗ₜ[K] x) (1 ⊗ₜ[K] y)
  simpa only [V.onTest_base,W.onTest_base,bilinear_tmul,one_mul,Algebra.algebraMap_self_apply] using e

variable {B : M →ₗ[K] Module.Dual K M}

/-- Perfection takes values in the full S-linear dual. -/
theorem perfect [Module.Finite K M] (h : Form V B) :
    Function.Bijective (bilinear S B) := by
  have hi : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    exact h.left x fun y => LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
  have hs : Function.Surjective B :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (@Subspace.dual_finrank_eq K M _ _ _).symm).mp hi
  let e := LinearEquiv.ofBijective B ⟨hi,hs⟩
  have hb : Function.Bijective (B.baseChange S) := (e.baseChange K S M _).bijective
  have he : Function.Bijective (extend (K := K) (M := M) S) := extend_bijective S
  exact (LinearMap.liftBaseChangeEquiv S).bijective.comp (he.comp hb)

theorem flip (Q : M →ₗ[K] Module.Dual K N) :
    (bilinear S Q).flip = bilinear S Q.flip := by
  apply unique
  intro x y
  rw [LinearMap.flip_apply,bilinear_tmul,LinearMap.flip_apply,one_mul,one_mul]

theorem perfect_flip [Module.Finite K M] (h : Form V B) :
    Function.Bijective (bilinear S B).flip := by
  rw [flip]
  exact perfect S (V := V) (B := B.flip) ⟨fun g x y => h.invariant g y x,h.right,h.left⟩

theorem symmetric (h : ∀ x y, B x y = B y x) (x y : S ⊗[K] M) :
    bilinear S B x y = bilinear S B y x := by
  have he : B.flip = B := LinearMap.ext fun u => LinearMap.ext fun v => h v u
  have ht := flip S B
  rw [he] at ht
  exact LinearMap.congr_fun (LinearMap.congr_fun ht.symm x) y

/-- Polarize first. Skew symmetry alone would lose the diagonal in characteristic two. -/
theorem alternating (h : ∀ x, B x x = 0) (x : S ⊗[K] M) :
    bilinear S B x x = 0 := by
  have hs : ∀ u v, B v u = -B u v := by
    intro u v
    have e := h (u+v)
    rw [map_add B,LinearMap.add_apply,map_add,map_add,h,h,zero_add,add_zero] at e
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans e)
  have ht : (bilinear S B).flip = -bilinear S B := by
    apply ext_one
    intro u v
    rw [LinearMap.flip_apply,LinearMap.neg_apply,LinearMap.neg_apply,bilinear_tmul,
      bilinear_tmul,hs u v,map_neg,mul_neg]
  induction x using TensorProduct.inductionOn with
  | tmul s x => rw [bilinear_tmul,h,map_zero,mul_zero]
  | add x y hx hy =>
    have hxy : bilinear S B y x = -bilinear S B x y :=
      LinearMap.congr_fun (LinearMap.congr_fun ht x) y
    rw [map_add (bilinear S B),LinearMap.add_apply,map_add,map_add,hx,hy,zero_add,add_zero,hxy,add_neg_cancel]

#print axioms bilinear_apply
#print axioms bilinear_tmul
#print axioms unique
#print axioms natural
#print axioms linear_natural
#print axioms linear_invariant
#print axioms dual_test
#print axioms invariant
#print axioms invariant_iff
#print axioms perfect
#print axioms perfect_flip
#print axioms symmetric
#print axioms alternating
end PhaseTwo.Manuscript.Forms.Test
end
