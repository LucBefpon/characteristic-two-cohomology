import EveCartierField
import EveCartierCompare
import CanonicalOrbitVector
import CanonicalOrbitForm

/-!
# The invariant volume on the given dense quotient

Use right translation on the inverse chart of Trace.Chart. All the
multiderivations and forms are those of the released Picard comparison.
The ratio of any top multiderivation to the symbol descends by the
image clause of that very chart.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.OrbitRank CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.ManuscriptEmbedding PhaseTwo.OrbitFieldGradedLocal
open PhaseTwo.ManuscriptPicard (poly canonical)
open CanonicalOrbit CanonicalOrbit.Commutator
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

variable {K A R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing R] [Algebra K R] [Algebra.FiniteType K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {X : G.AlgebraAction R} {j : R →ₐ[K] A} {C : R →+ R} {v z : R}
    (red : G.Reductive) (f : Frame p X j C v z)

omit [Algebra.FiniteType K R] in
private theorem seen (red : G.Reductive) (f : Frame p X j C v z) {a : R} (ha : a ≠ 0) :
    ∃ u : G.Point K, u.eval (j a) ≠ 0 := by
  by_contra! h
  apply ha
  apply f.chart.inj
  apply G.separating_of_smooth red.smooth
  intro u
  rw [h,map_zero,map_zero]

include red f in
theorem chart_dimension (u : G.Point K) :
    ringKrullDim R = Module.finrank K (tangentSpace (u.eval.comp j)) := by
  let := red.domain
  let := Function.Injective.isDomain j f.chart.inj
  have sep := G.separating_of_smooth red.smooth
  apply (PhaseTwo.ManuscriptOrbit.Smooth.regular_iff _).mp
  apply regular_dense sep X
  intro a b he
  apply f.chart.inj
  apply sep
  intro w
  have h (y : R) :
      (w⁻¹*u).eval (X.orbitAt (u.eval.comp j) y) = w.eval (j y) := by
    rw [orbitAt_eval,AlgHom.comp_apply,f.chart.act,← G.regular_apply,G.regular_right,
      mul_inv_rev,inv_inv,mul_inv_cancel_left,G.regular_apply]
  rw [← h,← h,he]

variable [CharP R 2] {n : ℕ}

include red f in
theorem trace_order (hd : ringKrullDim R = ↑n) :
    Order (squared C) n ∧ ∃ x, symbol (squared C) n x ≠ 0 := by
  let := red.domain
  let := Function.Injective.isDomain j f.chart.inj
  have hn : squared C ≠ 0 := by
    intro he
    have h : (C z)^2 = 0 := DFunLike.congr_fun he z
    rw [f.unit,one_pow] at h
    exact one_ne_zero h
  obtain ⟨m,hm,x,hx⟩ := top_symbol K (squared_linear f.dual.linear) hn
  obtain ⟨u,hu⟩ := seen red f hx
  have ht := tangent_dim (p := u.eval.comp j) (x := x) f.dual.linear hm hu
  have h := chart_dimension red f u
  rw [hd,ht] at h
  have he : n = m := by exact_mod_cast h
  rw [he]
  exact ⟨hm,x,hx⟩

omit [Algebra.FiniteType K A] [Algebra.FiniteType K R] in
theorem symbol_invariant (f : Frame p X j C v z) (g : G.Point K) (x : Fin n → R) :
    symbol (squared C) n (X.act g ∘ x) = X.act g (symbol (squared C) n x) := by
  have h (a : R) : squared C (X.act g a) = (1 : K) • X.act g (squared C a) := by
    rw [one_smul,squared_apply,squared_apply,map_pow,f.invariant]
  exact (move_symbol (X.act g) h x).trans (one_smul K _)

include red f in
theorem symbol_cover (hd : ringKrullDim R = ↑n) :
    PhaseTwo.ManuscriptPicard.Frame j (fun x => j (symbol (squared C) n x)) := by
  obtain ⟨ho,x,hx⟩ := trace_order red f hd
  have hj := jacobian K (squared_linear f.dual.linear) ho
  refine ⟨?_,fun q => ?_,fun q => ?_⟩
  · constructor
    · intro s i a b
      rw [hj.add,map_add]
    · intro s i a b
      rw [hj.mul,map_add,map_mul,map_mul]
    · intro s i a
      rw [hj.constant,map_zero]
    intro s i k he
    rw [hj.repeat' _ _ _ he,map_zero]
  · rw [Fintype.card_fin]
    exact_mod_cast (chart_dimension red f (⟨q⟩ : G.Point K)).symm.trans hd
  obtain ⟨w,hw⟩ := seen red f hx
  let u : G.Point K := ⟨q⟩
  refine ⟨X.act (u⁻¹*w) ∘ x,?_⟩
  change u.eval (j (symbol _ _ _)) ≠ 0
  rw [symbol_invariant f,f.chart.act,← G.regular_apply,G.regular_right,
    mul_inv_cancel_left,G.regular_apply]
  exact hw

include red f in
theorem volume_basis (hd : ringKrullDim R = ↑n) :
    ∃ J : poly K (Fin n) R, J.val = symbol (squared C) n ∧
      Function.Bijective (fun a : R => a • J) ∧
      ∀ g : G.Point K, ∀ x, J.val (X.act g ∘ x) = X.act g (J.val x) := by
  let := red.domain
  let J := vector K (squared_linear f.dual.linear) (trace_order red f hd).1
  have h : PhaseTwo.ManuscriptPicard.Frame j (fun x => j (J.val x)) := symbol_cover red f hd
  obtain ⟨s,hs⟩ := h.somewhere
  refine ⟨J,rfl,?_,symbol_invariant f⟩
  constructor
  · intro a b hab
    have he : a * J.val s = b * J.val s := congrFun (congrArg Subtype.val hab) s
    apply f.chart.inj
    apply mul_right_cancel₀ hs
    rw [← map_mul,← map_mul,he]
  intro W
  obtain ⟨a,ha⟩ := h.ratio W
  have hm : a ∈ j.range := by
    apply (f.chart.image _).mpr
    intro g hg
    apply mul_right_cancel₀ hs
    have he := f.chart.fixed (W.val s) g hg
    rw [ha] at he
    change Arc.leftPull g (a * j (J.val s)) = _ at he
    rw [map_mul,show Arc.leftPull g (j (J.val s)) = _ from f.chart.fixed (J.val s) g hg] at he
    exact he
  obtain ⟨b,rfl⟩ := hm
  refine ⟨b,Subtype.ext (funext fun t => f.chart.inj ?_)⟩
  change j (b * J.val t) = j (W.val t)
  rw [ha,map_mul]
  rfl

/- The dual basis of the symbol is a genuine canonical-module generator. -/
include red f in
theorem invariant_volume (hd : ringKrullDim R = ↑n) :
    ∃ ω : canonical K (Fin n) R, Function.Bijective (fun a : R => a • ω) ∧
      (∀ g : G.Point K, pushForm (Isomorphism.actEquiv X g) ω = ω) ∧
      ∃ J : poly K (Fin n) R, J.val = symbol (squared C) n ∧ ω J = 1 := by
  obtain ⟨J,hJ,hb,hg⟩ := volume_basis red f hd
  refine ⟨volume hb,?_,fun g => ?_,J,hJ,volume_apply hb⟩
  · exact (volumeEquiv hb).bijective
  have h := volume_natural hb (Isomorphism.actEquiv X g) 1
    (fun s => (hg g s).trans (one_smul K _).symm) 1
  rwa [map_one (Isomorphism.actEquiv X g),one_smul,volumeEquiv_one] at h

#print axioms trace_order
#print axioms symbol_cover
#print axioms volume_basis
#print axioms invariant_volume
end EveCartier
end
