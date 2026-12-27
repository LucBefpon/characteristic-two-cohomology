import CharTwo.InvariantNormal
import CharTwo.SymbolPGLHopf
import CharTwo.PointSeparation

/-!
# Quotient by a central subgroup on geometric points

For any point-separating affine group the regular functions invariant
under a central subgroup form a Hopf subalgebra. We construct the group
and projection first. Finite generation is treated separately.
-/
namespace PhaseTwo.Residual
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B R : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] {G : AffineGroup K A} {H : Subgroup (G.Point K)}

theorem translate (g h : G.Point K) (a : A) :
    g.eval (G.rightPull h a) = (g*h).eval a := G.regular_right a h g

theorem invariant_iff (hs : G.separating) (a : A) :
    a ∈ G.rightInvariants H ↔ ∀ z ∈ H, ∀ g : G.Point K, (g*z).eval a = g.eval a := by
  simp only [mem_rightInvariants]
  exact ⟨fun h z hz g => by rw [← translate,h z hz],fun h z hz => hs fun g => by
    rw [translate,h z hz]⟩

theorem inv_mem (hs : G.separating) (hc : H ≤ Subgroup.center (G.Point K))
    {a : A} (ha : a ∈ G.rightInvariants H) : G.σ a ∈ G.rightInvariants H := by
  refine (invariant_iff hs _).mpr fun z hz g => ?_
  rw [← Point.inv_eval,← Point.inv_eval,mul_inv_rev,
    ← Subgroup.mem_center_iff.mp (hc (H.inv_mem hz)) g⁻¹]
  exact (invariant_iff hs _).mp ha _ (H.inv_mem hz) _

theorem left_fixed (hs : G.separating) {a : A} (ha : a ∈ G.rightInvariants H) (x : G.Point K) :
    slice x.eval.toLinearMap (G.Δ a) ∈ G.rightInvariants H := by
  have h (g : G.Point K) : g.eval (slice x.eval.toLinearMap (G.Δ a)) = (x*g).eval a :=
    (G.dual_right (G.pointDual x) (G.pointDual g) a).symm.trans (by rw [← map_mul]; rfl)
  refine (invariant_iff hs _).mpr fun z hz g => ?_
  rw [h,h,← mul_assoc]
  exact (invariant_iff hs _).mp ha z hz _

theorem right_fixed (hs : G.separating) (hc : H ≤ Subgroup.center (G.Point K))
    {a : A} (ha : a ∈ G.rightInvariants H) (x : G.Point K) :
    Bar.FiniteGroup.slice x.eval.toLinearMap (G.Δ a) ∈ G.rightInvariants H := by
  have h (g : G.Point K) :
      g.eval (Bar.FiniteGroup.slice x.eval.toLinearMap (G.Δ a)) = (g*x).eval a :=
    (G.dual_left (G.pointDual g) (G.pointDual x) a).symm.trans (by rw [← map_mul]; rfl)
  refine (invariant_iff hs _).mpr fun z hz g => ?_
  rw [h,h,mul_assoc,← Subgroup.mem_center_iff.mp (hc hz) x,← mul_assoc]
  exact (invariant_iff hs _).mp ha z hz _

theorem projected (hs : G.separating) (p : A →ₗ[K] A) (t : A ⊗[K] A)
    (hl : ∀ x : G.Point K, p (slice x.eval.toLinearMap t) = slice x.eval.toLinearMap t)
    (hr : ∀ x : G.Point K, p (Bar.FiniteGroup.slice x.eval.toLinearMap t) =
        Bar.FiniteGroup.slice x.eval.toLinearMap t) :
    TensorProduct.map p p t = t := by
  have h1 : TensorProduct.map p LinearMap.id t = t := by
    apply hs.tensor
    intro x
    refine Eq.trans ?_ (hr x)
    clear hl hr
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | tmul a b => rw [TensorProduct.map_tmul,Bar.FiniteGroup.slice_simple,
        Bar.FiniteGroup.slice_simple,map_smul]; rfl
  have h2 : TensorProduct.map LinearMap.id p t = t := by
    apply hs.tensor
    intro y
    apply hs
    intro x
    change x.eval.toLinearMap _ = x.eval.toLinearMap _
    rw [slice_exchange,slice_exchange,← hl x]
    apply congrArg y.eval.toLinearMap
    clear h1 hl hr
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
    | tmul a b => rw [TensorProduct.map_tmul,slice_tmul,slice_tmul,map_smul]; rfl
  have he := congrArg (TensorProduct.map p (LinearMap.id (R := K) (M := A))) h2
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp,LinearMap.comp_id,LinearMap.id_comp,h1] at he
  exact he

theorem delta_mem (hs : G.separating) (hc : H ≤ Subgroup.center (G.Point K))
    (a : G.rightInvariants H) :
    G.Δ a.val ∈ (Algebra.TensorProduct.map (G.rightInvariants H).val (G.rightInvariants H).val).range := by
  let i := (G.rightInvariants H).val.toLinearMap
  obtain ⟨p,hp⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have he (b : A) (hb : b ∈ G.rightInvariants H) : (i.comp p) b = b :=
    congrArg i (LinearMap.congr_fun hp ⟨b,hb⟩)
  refine ⟨TensorProduct.map p p (G.Δ a.val),?_⟩
  change TensorProduct.map i i _ = _
  rw [← LinearMap.comp_apply,← TensorProduct.map_comp]
  exact projected hs _ _ (fun x => he _ (left_fixed hs a.property x))
    (fun x => he _ (right_fixed hs hc a.property x))

variable (hs : G.separating) (hc : H ≤ Subgroup.center (G.Point K))


def delta : G.rightInvariants H →ₐ[K] (G.rightInvariants H) ⊗[K] (G.rightInvariants H) :=
  let f := Algebra.TensorProduct.map (G.rightInvariants H).val (G.rightInvariants H).val
  let hf := PGL2.tensor_injective (f := (G.rightInvariants H).val) (g := (G.rightInvariants H).val) Subtype.val_injective Subtype.val_injective
  (AlgEquiv.ofInjective f hf).symm.toAlgHom.comp
    ((G.Δ.comp (G.rightInvariants H).val).codRestrict f.range (delta_mem hs hc))

theorem delta_spec (a : G.rightInvariants H) :
    G.Δ ((G.rightInvariants H).val a) = Algebra.TensorProduct.map (G.rightInvariants H).val (G.rightInvariants H).val (delta hs hc a) := by
  let f := Algebra.TensorProduct.map (G.rightInvariants H).val (G.rightInvariants H).val
  let e := AlgEquiv.ofInjective f (PGL2.tensor_injective
    (f := (G.rightInvariants H).val) (g := (G.rightInvariants H).val) Subtype.val_injective Subtype.val_injective)
  exact congrArg Subtype.val (e.apply_symm_apply ⟨G.Δ a.val,delta_mem hs hc a⟩).symm

def quotientGroup : AffineGroup K (G.rightInvariants H) :=
  PGL2.hopfSub G (G.rightInvariants H).val Subtype.val_injective (delta hs hc)
    ((G.σ.comp (G.rightInvariants H).val).codRestrict _ fun a => inv_mem hs hc a.property) (delta_spec hs hc) (fun _ => rfl)

def projection : G.Hom (quotientGroup hs hc) := Hom.ofComul (G.rightInvariants H).val (delta_spec hs hc)

end
end PhaseTwo.Residual
