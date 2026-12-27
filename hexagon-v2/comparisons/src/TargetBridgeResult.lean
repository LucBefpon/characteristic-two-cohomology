import TargetBridgeCoordinates

/-! Keep the full canonical, compatibility and Further conclusions of
the supplied quotient theorem. No auxiliary source field or local
coordinate map is required. The move is the original product action. -/
namespace TargetBridge
open TopologicalSpace PrimeSpectrum LRS CharTwo CharTwo.AffineGroup
open Char2Atlas QuotAtlas
open PhaseTwo.ManuscriptEmbedding (Extension RationalCanonical)
open scoped TensorProduct
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option synthInstance.maxHeartbeats 170000

variable {K R A Y D : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [TopologicalSpace Y] [TopologicalSpace D] {P : LRS K Y} {M : LRS K D}
    [IrreducibleSpace Y] [∀ y, IsReduced (P.stalk y)] [∀ y, IsIntegrallyClosed (P.stalk y)]
    [CharP K 2] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {X : G.AlgebraAction R} {j : R →ₐ[K] A}
    {red : G.Reductive} {B : G.Flag} {d : B.Data} {C : R →+ R} {H : Further X}
    {b : Binary P (Spec K A) M} {a : Hom M P} (aff : AffineOpens P)

theorem AffineOpens.result (hs : Separated P) {i : Hom (openSpec K (zariski (OrbitOpen.charts j))) P}
    (hi : i.IsOpenImmersion) (he : Equivariant X b a i) (up : Embeddings red d X j C H) :
    let h := aff.locally
    let g := h.generic
    let c := g.cover h
    let O := hi.image
    letI := local_of_cover c.charts c.cover
    ∃ (_ : Algebra R g.E) (_ : IsScalarTower K R g.E) (_ : IsFractionRing R g.E)
      (p : g.sheaf.Patch R O) (α : Action X g.sheaf.stalks) (e : R ≃ₐ[K] P.obj O)
      (F : g.E →+ g.E) (τ : Operator (Base.rings K R g.E) 1) (ψ : g.sheaf.FMap),
      p.pt = primeAt hi.param.symm ∧ e.toAlgHom = p.coord ∧
      (∀ r, i.pull O (p.coord r) = openSection K (preimage i.cont O) r) ∧
      (∀ β : Action X g.sheaf.stalks, β = α) ∧
      (∀ v y, atGroup b a v y = α.move v y) ∧
      p.identification.Equivariant α (Base.action X g.E) ∧ H g.E Y g.sheaf.stalks α ∧
      Extension C F ∧ RationalCanonical d X F ∧
      GivenSheaf.Result c p d α C F τ ψ ∧
      ∃ ho : α.Invariant ⊤ (O : Set Y), ∀ (v : G.Point K) (r : R),
        c.pullTo α v (U := O) (V := O) (fun _ m => ho v (Subgroup.mem_top _) m) (e r) =
          e (X.act v r) := by
  intro h g c O
  let := local_of_cover c.charts c.cover
  let := productDomain red g.E
  let : ∀ t, IsDomain (g.T h t ⊗[K] A) := fun t => Product.chartDomain (g.T h t) A
  obtain ⟨_,hu,all⟩ := up
  obtain ⟨k,hk⟩ := coordinates g h hi hu
  let al := (k.scalar hu).toRingHom.toAlgebra
  let tw := k.tower hu
  let fr := k.fraction c hu
  obtain ⟨α,uniq,pts,eq,extra,ho,e,ee,_,reg,F,τ,ψ,ext,can,result,_⟩ :=
    all g.E Y Y g.sheaf (g.T h) c O hi.param.symm k (g.closed h hs)
      (fun t => (g.onProduct h b a t).pt) (fun t => g.product_pull h b a t) (g.onClosed h hi he)
  exact ⟨al,tw,fr,k.targetPatch hu c,α,e,F,τ,ψ,rfl,ee,hk,uniq,g.move_eq h pts,eq,extra,
    ext,can,result,ho,reg⟩

#print axioms AffineOpens.result

end
end TargetBridge
