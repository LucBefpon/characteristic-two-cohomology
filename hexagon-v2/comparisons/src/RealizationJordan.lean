import RealizationPrimary
import CharTwo.LocalConjugation

/-! # The semisimple part of a field point, constructed in the group

On the right regular action multiply the generalized eigenspace for
each eigenvalue by that scalar, then evaluate at the identity. The
product formula makes this a point of the same affine group. Matrix
coefficients identify its action on every regular finite module.
-/
noncomputable section
namespace PhaseTwo.Manuscript.Forms.Realization

open Module Module.End CharTwo CharTwo.Symbol CharTwo.AffineGroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 480000

variable {L V B : Type} [Field L] [CommRing B] [Algebra L B] {G : AffineGroup L B}
  [AddCommGroup V] [Module L V] {π : Action L (G.Point L) V}

theorem linearCoefficient (sep : G.separating) (reg : Flag.RegularCoefficients π)
    (ℓ : V →ₗ[L] L) :
    ∃ f : V →ₗ[L] B, (∀ g x, (g : G.Point L).eval (f x) = ℓ (π g x)) ∧
      ∀ g, (G.regularR g).comp f = f.comp (π g) := by
  choose a ha using reg ℓ
  let f : V →ₗ[L] B := {
    toFun := a
    map_add' := fun x y => sep fun g => by rw [map_add,ha,ha,ha,map_add,map_add]
    map_smul' := fun c x => sep fun g => by
      rw [RingHom.id_apply,map_smul,ha,ha,map_smul,map_smul] }
  have hf (g : G.Point L) (x : V) : g.eval (f x) = ℓ (π g x) := ha x g
  refine ⟨f,hf,fun g => LinearMap.ext fun x => sep fun y => ?_⟩
  rw [LinearMap.comp_apply,LinearMap.comp_apply,← G.regular_apply,G.regular_right,G.regular_apply,
    hf,hf,map_mul,mul_apply_eq_comp]

variable [IsAlgClosed L]

def jordanLinear (g : G.Point L) : B →ₗ[L] L :=
  let e := (G.regularR g).independent_maxGenEigenspace.linearEquiv (orbitPrimary G g)
  let f := fun a : L => a • (G.ε.toLinearMap.comp ((G.regularR g).maxGenEigenspace a).subtype)
  (DFinsupp.lsum L f).comp e.symm.toLinearMap

variable {g : G.Point L}

theorem jordanPrimary {x : B} {a : L} (hx : x ∈ (G.regularR g).maxGenEigenspace a) :
    jordanLinear g x = a * G.ε x := by
  rw [jordanLinear,LinearMap.comp_apply,LinearEquiv.coe_coe,
    iSupIndep.linearEquiv_symm_apply _ _ hx,DFinsupp.lsum_single]
  rfl

omit [IsAlgClosed L] in
@[elab_as_elim] theorem primaryInduction (f : End L V)
    (h : ⨆ a, f.maxGenEigenspace a = ⊤) {motive : V → Prop} (x : V)
    (mem : ∀ a x, x ∈ f.maxGenEigenspace a → motive x)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y)) : motive x :=
  Submodule.iSup_induction _ (motive := motive) (by rw [h]; exact Submodule.mem_top) mem zero add

theorem jordanMul (g : G.Point L) (x y : B) :
    jordanLinear g (x*y) = jordanLinear g x * jordanLinear g y := by
  induction x using primaryInduction (G.regularR g) (orbitPrimary G g) with
  | zero => rw [zero_mul,map_zero,zero_mul]
  | add x y hx hy => rw [add_mul,map_add,hx,hy,map_add,add_mul]
  | mem a x hx =>
    induction y using primaryInduction (G.regularR g) (orbitPrimary G g) with
    | zero => rw [mul_zero,map_zero,mul_zero]
    | add _ _ hu hv => rw [mul_add,map_add,hu,hv,map_add,mul_add]
    | mem b y hy =>
      have h : x*y ∈ (G.regularR g).maxGenEigenspace (a*b) := primaryProduct (G.rightPull g) hx hy
      rw [jordanPrimary h,jordanPrimary hx,jordanPrimary hy,map_mul,mul_mul_mul_comm]

def jordanPoint (g : G.Point L) : G.Point L := by
  have h : (1 : B) ∈ (G.regularR g).maxGenEigenspace 1 :=
    eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr (by
      rw [one_smul];exact map_one (G.rightPull g)))
  have h1 : jordanLinear g 1 = 1 := by rw [jordanPrimary h,one_mul,map_one]
  exact ⟨{ jordanLinear g with
    map_one' := h1
    map_zero' := map_zero (jordanLinear g)
    map_mul' := jordanMul g
    commutes' := fun c => by
      change jordanLinear g (algebraMap L B c) = algebraMap L L c
      rw [Algebra.algebraMap_eq_smul_one,map_smul,h1,Algebra.algebraMap_eq_smul_one] }⟩

theorem jordanAction (sep : G.separating) (reg : Flag.RegularCoefficients π)
    {x : V} {a : L} (hx : x ∈ (π g).maxGenEigenspace a) :
    π (jordanPoint g) x = a • x := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff L _).mp
  intro ℓ
  rw [map_sub,sub_eq_zero]
  obtain ⟨f,hf,he⟩ := linearCoefficient sep reg ℓ
  have h := jordanPrimary (mapsTo_genEigenspace_of_comp f (he g) a ⊤ hx)
  change (jordanPoint g).eval (f x) = a * G.ε (f x) at h
  have h1 : G.ε (f x) = ℓ x := by
    rw [← G.regular_one,G.regular_apply,hf,map_one,one_apply_eq_self]
  rw [← hf,h,h1,map_smul,smul_eq_mul]

theorem jordanCommute [Module.Finite L V] (sep : G.separating)
    (reg : Flag.RegularCoefficients π) {c : G.Point L} (hc : c*g = g*c) :
    π c * π (jordanPoint g) = π (jordanPoint g) * π c := by
  have hgc : Commute (π g) (π c) := by rw [Commute,SemiconjBy,← map_mul,← map_mul,hc]
  apply LinearMap.ext
  intro x
  induction x using primaryInduction (π g) (primarySpan _) with
  | zero => rw [map_zero,map_zero]
  | add _ _ ha hb => rw [map_add,map_add,ha,hb]
  | mem a y hy =>
    rw [mul_apply_eq_comp,mul_apply_eq_comp,jordanAction sep reg hy,map_smul,
      jordanAction sep reg (mapsTo_maxGenEigenspace_of_comm hgc a hy)]

theorem jordanSpan [Module.Finite L V] (sep : G.separating)
    (reg : Flag.RegularCoefficients π) (g : G.Point L) :
    ⊤ ≤ Submodule.span L {v : V | ∃ a : L, π (jordanPoint g) v = a • v} := by
  rw [← primarySpan (π g)]
  exact iSup_le fun a _ hy => Submodule.subset_span ⟨a,jordanAction sep reg hy⟩

#print axioms jordanPoint
#print axioms jordanAction
#print axioms jordanCommute
end PhaseTwo.Manuscript.Forms.Realization
