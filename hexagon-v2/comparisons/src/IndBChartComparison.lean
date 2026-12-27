import IndBChartAction
import IndBProduct
import IndBWeight

/-!
The release's induced module as regular functions in the affine atlas
of G/B⁻, with explicit translation, restriction and multiplication.
Dominance is recovered from nonvanishing.
-/
noncomputable section
namespace IndB
open CharTwo CharTwo.AffineGroup Cell Cell.Atlas
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A R S T : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] [CommRing T] [Algebra K T]
  {G : AffineGroup K A}

private theorem eval_base (f : R →ₐ[K] S) (u : S →ₐ[K] T) (g : G.Point T)
    (x : R ⊗[K] A) :
    eval u g (TensorProduct.map f.toLinearMap LinearMap.id x) = eval (u.comp f) g x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    unfold eval at *
    rw [map_add,map_add,map_add,hx,hy]
  | tmul r a =>
    rw [TensorProduct.map_tmul,LinearMap.id_apply,eval_tmul,eval_tmul]
    rfl

namespace Borel
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
  {F : G.Flag} (d : F.Data) (red : G.Reductive) (a b : F.P)

abbrev ChartSpace (R : Type) [CommRing R] [Algebra K R] :=
  (charts d red).regular (d.lowerCharacter red a) R

def chartOver (R : Type) [CommRing R] [Algebra K R] :
    (R ⊗[K] ↥(d.nabla a)) ≃ₗ[R] ChartSpace d red a R :=
  (over d red a R).trans ((charts d red).chartLinear _ _)

def chartGround : d.nabla a ≃ₗ[K] ChartSpace d red a K :=
  (ground d red a).trans ((charts d red).chartLinear _ _)

theorem chart_eval (x : R ⊗[K] ↥(d.nabla a)) (f : R →ₐ[K] S)
    (t : (charts d red).tags) (u : d.upperScheme.Point S) :
    eval f u ((chartOver d red a R x).val t) =
      eval f (liftPoint d.upperInclusion t.val u) ((d.sectionCoordinate red a).baseChange R x) :=
  ((charts d red).onChart_eval (over d red a R x) f t u).trans (over_value d red a x f _)

theorem chart_natural (f : R →ₐ[K] S) (x : R ⊗[K] ↥(d.nabla a))
    (t : (charts d red).tags) :
    (chartOver d red a S (TensorProduct.map f.toLinearMap LinearMap.id x)).val t =
      TensorProduct.map f.toLinearMap LinearMap.id ((chartOver d red a R x).val t) := by
  change (charts d red).onChart (over d red a S _) t =
    TensorProduct.map f.toLinearMap LinearMap.id ((charts d red).onChart (over d red a R x) t)
  rw [←over_natural,←eval_generic (G := d.upperScheme) (TensorProduct.map _ _ _),
    eval_base,onChart_eval,onChart,H0.restrict_value]

/-- The chart action test contains only the group law and scalar formulas. -/
theorem chart_action (g : G.Point R) (x y : R ⊗[K] ↥(d.nabla a)) :
    Transports g (chartOver d red a R x) (chartOver d red a R y) ↔
      y = (d.costandard red a).onTest R g x := by
  rw [←(over d red a R).injective.eq_iff,equivariant]
  exact transport_read g _ _ (charts d red)

theorem chart_product (x : d.nabla a) (y : d.nabla b) (t : (charts d red).tags) :
    (chartGround d red (a+b) ((d.cartanPair red a b).val (x ⊗ₜ[K] y))).val t =
      (chartGround d red a x).val t * (chartGround d red b y).val t := by
  change (charts d red).onChart (ground d red (a+b) _) t =
    (charts d red).onChart (ground d red a x) t * (charts d red).onChart (ground d red b y) t
  rw [ground_product,onChart,onChart,onChart,product_value]

theorem chart_unit (t : (charts d red).tags) :
    (chartGround d red 0 ⟨1,d.nabla_one⟩).val t = 1 := by
  change (charts d red).onChart (ground d red 0 ⟨1,d.nabla_one⟩) t = _
  rw [ground_unit,onChart,unit_value]

theorem chart_nonzero :
    Nontrivial (ChartSpace d red a K) ↔ d.Dominant a := by
  let e := chartGround d red a
  constructor
  · intro h
    obtain ⟨x,hx⟩ := exists_ne (0 : ChartSpace d red a K)
    have hn : G.Induced d.weights a ≠ ⊥ := by
      intro hb
      have hm : (e.symm x).val ∈ G.Induced d.weights a := (e.symm x).property
      rw [hb,Submodule.mem_bot] at hm
      exact (e.symm.map_ne_zero_iff.mpr hx) (Subtype.ext hm)
    let p := d.orderSectionData red
    exact Flag.Data.induced_dominant p.big p.parameters (p.parameters.contracts p.positive) hn
  intro ha
  exact ⟨e (normalized d red a ha).f,0,e.map_ne_zero_iff.mpr (normalized d red a ha).nonzero⟩

#print axioms chartOver
#print axioms chartGround
#print axioms chart_eval
#print axioms chart_natural
#print axioms chart_action
#print axioms chart_product
#print axioms chart_unit
#print axioms chart_nonzero
end Borel
end IndB
