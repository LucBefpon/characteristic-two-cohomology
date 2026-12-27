import PhaseTwo.COrderRestriction

/-!
# The coaction on the associated graded of the invariant orbit ring

The formula is checked for every distribution in the full linear dual
and every leading term. This also proves uniqueness of the coaction.
-/
namespace PhaseTwo.Orbit
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Symbol CharTwo.Extension.FaceData CharTwo.Extension.TangentAndRees
open CharTwo.ExtensionA204.FaceAndDoubleRees
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {red : G.Reductive} {x y z : Null G}

theorem order_stable (red : G.Reductive) (x : Null G) (q : ℕ)
    (b : groupRing red x) (hb : b ∈ orderAtOne red x q) (u : G.Dual) :
    (onGroupRing red x).rep.action u b ∈ orderAtOne red x q := by
  obtain ⟨a,ha,rfl⟩ := (order_is_image red x q b).mp hb
  rw [Equivariant.on_rep (fromTate_rational red x)]
  exact tate_filtered red x _ _ (G.tate_filtered red.smooth ha u)

def InducedOrder (red : G.Reductive) (x : Null G)
    (X : G.AlgebraAction (Gr (orderAtOne red x))) : Prop :=
  ∀ (q : ℕ) (b : groupRing red x) (hb : b ∈ orderAtOne red x q) (u : G.Dual),
    X.rep.action u (term (orderAtOne red x) q b hb) =
      term (orderAtOne red x) q _ (order_stable red x q b hb u)

theorem InducedOrder.unique {X Y : G.AlgebraAction (Gr (orderAtOne red x))}
    (h : InducedOrder red x X) (k : InducedOrder red x Y) : X.ρ = Y.ρ := by
  apply AlgHom.ext
  intro z
  apply Bar.FiniteGroup.slice_ext_right
  intro u
  change X.rep.action (Dual.ofLin G u) z = Y.rep.action (Dual.ofLin G u) z
  induction z using gr_induction (orderAtOne red x) with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | hom q b hb => exact (h q b hb _).trans (k q b hb _).symm

theorem order_intertwines (red : G.Reductive) (x : Null G)
    {X : G.AlgebraAction G.GrT} (hX : G.InducedGrAction X)
    {Y : G.AlgebraAction (Gr (orderAtOne red x))} (hY : Y.Equivariant (onLieRing red x)
      (actualSymbols red x).toAlgHom) (he : X.Equivariant G.extAction red.extSymbol.toAlgHom) :
    X.Equivariant Y (fromGr red x) ∧ InducedOrder red x Y := by
  have h : X.Equivariant Y (fromGr red x) := by
    apply equivariant_action.mpr
    intro u z
    apply (actualSymbols red x).injective
    change (actualSymbols red x).toAlgHom _ = _
    rw [← hY.on_rep,AlgEquiv.coe_toAlgHom,fromGr_square,fromGr_square,
      Equivariant.on_rep (fromExt_rational red x)]
    exact congrArg (fromExt red x) (he.on_rep u z)
  refine ⟨h,?_⟩
  intro q b hb u
  obtain ⟨a,ha,rfl⟩ := (order_is_image red x q _).mp hb
  obtain ⟨hu,hu'⟩ := hX q a ha u
  rw [← fromGr_term red x ha,h.on_rep,hu',fromGr_term]
  exact term_congr _ (Equivariant.on_rep (fromTate_rational red x) u a).symm

theorem order_action (red : G.Reductive) (x : Null G) :
    ∃ Y : G.AlgebraAction (Gr (orderAtOne red x)), InducedOrder red x Y ∧
      RationalIso Y (onLieRing red x) (actualSymbols red x) ∧
      ∀ X : G.AlgebraAction G.GrT, G.InducedGrAction X → X.Equivariant Y (fromGr red x) := by
  let e := actualSymbols red x
  obtain ⟨Y,hy⟩ := exists_of_injective (onLieRing red x) e.toAlgHom e.injective
    (fun _ _ => e.surjective _)
  obtain ⟨X,hX,he⟩ := red.extSymbol_rational
  obtain ⟨hr,hi⟩ := order_intertwines red x hX hy he.1
  refine ⟨Y,hi,⟨hy,hy.reverse⟩,?_⟩
  intro W hw
  apply equivariant_action.mpr
  intro u z
  rw [hr.on_rep]
  have h : X.rep.action u z = W.rep.action u z :=
    congrArg (Bar.FiniteGroup.slice u.lin) (DFunLike.congr_fun (hX.unique hw) z)
  rw [h]

end
end PhaseTwo.Orbit
