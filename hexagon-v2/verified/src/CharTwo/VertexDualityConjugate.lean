import CharTwo.VertexDualityGenerator
import CharTwo.VertexCanonicalLine

/-!
# Functorial conjugation on ordinary ambient Ext

The action uses the given automorphisms on the two rings. It sends a
cochain to the corresponding conjugate and respects the ordinary
boundary convention in degree zero.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K A P R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing P] [Algebra K P]
    [CommRing R] [Algebra K R] [Algebra P R]
    {G : AffineGroup K A} {X : G.AlgebraAction P} {Y : G.AlgebraAction R}

def Compatible (X : G.AlgebraAction P) (Y : G.AlgebraAction R) : Prop :=
  ∀ (g : G.Point K) (a : P), Y.act g (algebraMap P R a) = algebraMap P R (X.act g a)

variable (h : Compatible X Y) (g : G.Point K) {n : ℕ}

include h in
theorem Compatible.smul (a : P) (x : R) : Y.act g (a • x) = X.act g a • Y.act g x := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul,h g a]

def conjugate (n : ℕ) : Module.End K (Hom K P R n) where
  toFun z := {
    toFun x := action X g n (z (Y.act g⁻¹ x))
    map_add' x y := by rw [map_add,map_add,map_add]
    map_smul' a x := by
      rw [h.smul,map_smul,action_smul,act_inv_apply]
      rfl }
  map_add' x y := LinearMap.ext fun b => map_add (action X g n) (x _) (y _)
  map_smul' c x := LinearMap.ext fun b => map_smul (action X g n) c (x _)

theorem conjugate_apply (z : Hom K P R n) (x : R) :
    conjugate h g n z x = action X g n (z (Y.act g⁻¹ x)) := rfl

def conjugateZ (n : ℕ) : Module.End K (extCycles K P R n) where
  toFun z := ⟨conjugate h g (n+1) z.val,(mem_extCycles _).mpr fun a => by
    rw [conjugate_apply,←action_d,(mem_extCycles _).mp z.property,map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

theorem conjugateZ_apply (z : extCycles K P R n) (x : R) :
    (conjugateZ h g n z).val x = action X g (n+1) (z.val (Y.act g⁻¹ x)) := rfl

theorem conjugateZ_boundary {z : extCycles K P R n} (hz : z ∈ extBoundaries K P R n) :
    conjugateZ h g n z ∈ extBoundaries K P R n := by
  cases n with
  | zero =>
    rw [extBoundaries,ite_eq_left rfl,Submodule.mem_bot] at hz
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    obtain ⟨y,he⟩ := (mem_extBoundaries z).mp hz
    refine (mem_extBoundaries _).mpr ⟨conjugate h g (n+1) y,fun a => ?_⟩
    rw [conjugate_apply,←action_d,he]
    rfl

def onExt (n : ℕ) : Module.End K (Ext K P R n) :=
  ((extBoundaries K P R n).restrictScalars K).liftQ
    (((cls K P R n).restrictScalars K).comp (conjugateZ h g n))
    (fun _ hz => (Submodule.Quotient.mk_eq_zero _).mpr (conjugateZ_boundary h g hz))

theorem onExt_apply (z : extCycles K P R n) :
    onExt h g n (cls K P R n z) = cls K P R n (conjugateZ h g n z) := rfl

omit [Algebra K R] in
theorem cls_onto (x : Ext K P R n) : ∃ z, cls K P R n z = x :=
  (extBoundaries K P R n).mkQ_surjective x

def extAction (n : ℕ) : G.Point K →* Module.End K (Ext K P R n) where
  toFun g := onExt h g n
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := cls_onto x
    rw [onExt_apply,one_apply_eq_self]
    apply congrArg (cls K P R n)
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    rw [conjugateZ_apply,action_one,inv_one,Y.act_one]
    rfl
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := cls_onto x
    rw [mul_apply_eq_comp,onExt_apply,onExt_apply,onExt_apply]
    apply congrArg (cls K P R n)
    apply Subtype.ext
    apply LinearMap.ext
    intro a
    rw [conjugateZ_apply,conjugateZ_apply,conjugateZ_apply,action_mul,
      mul_inv_rev,Y.act_mul,AlgHom.comp_apply]

theorem extAction_cls (z : extCycles K P R n) :
    extAction h n g (cls K P R n z) = cls K P R n (conjugateZ h g n z) := rfl

end
end CharTwo.Canonical.Ambient
