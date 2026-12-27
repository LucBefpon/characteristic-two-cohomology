import PhaseTwo.ManuscriptEarlyHullTop

/-! # Vector-valued sections and tensor products in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

/-- Test the multiplicity space by all linear functionals on the original module. -/
def pair (S : Submodule K M) : S →ₗ[K] (Module.Dual K M → K) :=
  LinearMap.pi fun f => f.comp S.subtype

omit [IsAlgClosed K] in
theorem pair_injective (S : Submodule K M) : Function.Injective (pair S) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply Subtype.ext
  exact (Module.forall_dual_apply_eq_zero_iff K v.val).mp (fun f => congrFun hv f)

abbrev Tensor (d : F.Data) (a : F.P) (S : Submodule K M) := ↥(d.nabla a) ⊗[K] ↥S

/-- Evaluate a tensor of a section and a multiplicity vector at a point. -/
def eval (d : F.Data) (a : F.P) (S : Submodule K M) (g : G.Point K) :
    Tensor d a S →ₗ[K] M :=
  S.subtype.comp ((TensorProduct.lid K S).toLinearMap.comp
    (TensorProduct.map (Box.atPoint (d.nabla a) g) LinearMap.id))

theorem eval_tmul (f : d.nabla a) (x : S) (g : G.Point K) :
    eval d a S g (f ⊗ₜ[K] x) = f.val g • x.val := rfl

theorem eval_mem (z : Tensor d a S) (g : G.Point K) : eval d a S g z ∈ S :=
  Subtype.property _

theorem eval_map (f : S →ₗ[K] T) (z : Tensor d a S) (g : G.Point K) :
    eval d a T g (TensorProduct.map LinearMap.id f z) = (f ⟨_,eval_mem z g⟩).val := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq =>
    have he : (⟨_,eval_mem (p+q) g⟩ : S) = ⟨_,eval_mem p g⟩ + ⟨_,eval_mem q g⟩ :=
      Subtype.ext (map_add _ _ _)
    rw [map_add,map_add,hp,hq,he,map_add]
    rfl
  | tmul u v =>
    have he : (⟨_,eval_mem (u ⊗ₜ[K] v) g⟩ : S) = u.val g • v := rfl
    rw [TensorProduct.map_tmul,he,map_smul]
    rfl

theorem eval_natural {R : Submodule K N} (f : S →ₗ[K] R) (l : M →ₗ[K] N)
    (h : ∀ x : S, (f x).val = l x.val) (z : Tensor d a S) (g : G.Point K) :
    eval d a R g (TensorProduct.map LinearMap.id f z) = l (eval d a S g z) := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | tmul u v =>
    rw [TensorProduct.map_tmul,eval_tmul,eval_tmul,LinearMap.id_apply,h,map_smul]

theorem eval_act (z : Tensor d a S) (g y : G.Point K) :
    eval d a S y (TensorProduct.map (inducedAct d.weights a g) LinearMap.id z) =
      eval d a S (g⁻¹*y) z := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | tmul u v => rw [TensorProduct.map_tmul]; rfl

section FiniteSections
variable (d : F.Data) (a : F.P) (S : Submodule K M)
    [Module.Finite K (d.nabla a)]

def tensorEquiv : Tensor d a S ≃ₗ[K] Box (d.nabla a) (pair S).range :=
  (TensorProduct.congr (LinearEquiv.refl K (d.nabla a))
    (LinearEquiv.ofInjective (pair S) (pair_injective S))).trans (Box.equiv _ _)

theorem tensorEquiv_eval (z : Tensor d a S) (g : G.Point K) (f : Module.Dual K M) :
    (tensorEquiv d a S z).val (g,f) = f (eval d a S g z) := by
  induction z using TensorProduct.inductionOn with
  | add p q hp hq =>
    rw [map_add, Submodule.coe_add, Pi.add_apply, hp, hq, map_add, map_add]
  | tmul u v => rw [eval_tmul,map_smul,smul_eq_mul]; rfl

theorem eval_ext {y z : Tensor d a S} (h : ∀ g, eval d a S g y = eval d a S g z) :
    y = z := by
  apply (tensorEquiv d a S).injective
  apply Subtype.ext
  funext ⟨g,f⟩
  rw [tensorEquiv_eval,tensorEquiv_eval,h]

theorem tensor_exists (b : G.Point K → M) (hv : ∀ g, b g ∈ S)
    (hf : ∀ f : Module.Dual K M, (fun g => f (b g)) ∈ d.nabla a) :
    ∃ z : Tensor d a S, ∀ g, eval d a S g z = b g := by
  let w : Box (d.nabla a) (pair S).range :=
    ⟨fun p => p.2 (b p.1),hf,fun g => ⟨⟨b g,hv g⟩,rfl⟩⟩
  obtain ⟨z,hz⟩ := (tensorEquiv d a S).surjective w
  refine ⟨z,fun g => sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp ?_)⟩
  intro f
  rw [map_sub,← tensorEquiv_eval,hz,sub_eq_zero]

theorem eval_section (z : Tensor d a S) (f : Module.Dual K M) :
    (fun g => f (eval d a S g z)) ∈ d.nabla a := by
  have he := (tensorEquiv d a S z).property.1 f
  simpa only [tensorEquiv_eval] using he

end FiniteSections

end
end PhaseTwo.Manuscript.Hull
