import PhaseTwo.ABDegreeSeries

/-! # Evaluation in a costandard quotient and its highest weight -/

namespace PhaseTwo.ABDegree
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.AffineGroup.Flag
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A M : Type} [Field K] [Infinite K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] {L : AffineGroup K A} {F : L.Flag}
    {d : F.Data} {V : L.Representation M}
    {P Q S T U : Submodule K M} {μ : F.P}


/-- A genuine costandard quotient in an ambient representation. -/
structure Section (d : F.Data) (V : L.Representation M)
    (P Q : Submodule K M) (μ : F.P) where
  le : P ≤ Q
  stable : Weights.Stable V.onPoints Q
  dominant : d.Dominant μ
  q : Q →ₗ[K] d.nabla μ
  onto : Function.Surjective q
  ker : ∀ x : Q, q x = 0 ↔ x.val ∈ P
  act : ∀ (g : L.Point K) (x : Q),
    q ⟨V.onPoints g x.val,stable g _ x.property⟩ = inducedAct d.weights μ g (q x)

namespace Section
variable (s : Section d V P Q μ)

include s in
theorem link : Link d V P Q :=
  ⟨s.le,s.stable,Or.inr ⟨μ,s.dominant,s.q,s.onto,s.ker,s.act⟩⟩

theorem vanishes_off {a : F.P} (ha : a ≠ μ) {x : Q} (h : x.val ∈ d.weight V a) :
    (s.q x).val 1 = 0 := by
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) ha
  let g := F.T.τ t
  have ht' : g ∈ d.weights.torus := ⟨t,rfl⟩
  have e : inducedAct d.weights μ g (s.q x) = (F.T.χ a g) • s.q x := by
    rw [← s.act,← map_smul]
    exact congrArg s.q (Subtype.ext ((d.weights.mem_eig _).mp h g ht'))
  have eq := congrArg (fun z : d.nabla μ => z.val 1) e
  change (inducedAct d.weights μ g (s.q x)).val 1 = F.T.χ a g * (s.q x).val 1 at eq
  rw [inducedAct_apply,mul_one,← one_mul g⁻¹,(s.q x).property.2.2 1 g ht'] at eq
  change F.T.χ μ (F.T.τ t) * (s.q x).val 1 = F.T.χ a (F.T.τ t) * (s.q x).val 1 at eq
  rw [F.T.χ_apply,F.T.χ_apply] at eq
  by_contra he
  exact ht (Units.ext (mul_right_cancel₀ he eq.symm))

theorem eval_proj (x : Q) :
    (s.q ⟨(d.split V).proj μ x.val,
      (d.split V).proj_mem (fun t _ => s.stable t) x.property μ⟩).val 1 = (s.q x).val 1 := by
  let w := d.split V
  let v (a : F.P) : Q := ⟨w.proj a x.val,w.proj_mem (fun t _ => s.stable t) x.property a⟩
  let f : Q →ₗ[K] K := (LinearMap.proj (1 : L.Point K)).comp ((d.nabla μ).subtype.comp s.q)
  have he : ∑ a ∈ w.support x.val, v a = x := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    exact w.sum_proj x.val
  change f (v μ) = f x
  conv_rhs => rw [← he,map_sum]
  symm
  apply Finset.sum_eq_single μ
  · intro a _ ha
    exact s.vanishes_off ha (x := v a) (w.weight_proj a x.val)
  intro h
  have hz : v μ = 0 := Subtype.ext (w.zero_outside h)
  rw [hz,map_zero]

theorem top_eval (cell : BigCell d.weights) (up : (d.split V).Raises)
    {a : F.P} (hQ : Q ≤ d.W V (d.height a))
    {x : Q} (hx : x.val ∈ d.weight V a) (hz : (s.q x).val 1 = 0) : x.val ∈ P := by
  have hh := (d.split V).proj_highest up (hQ x.property) (show d.height a = _ from rfl)
  rw [(d.split V).proj_same hx] at hh
  apply (s.ker x).mp
  refine cell.oppositeCell.zero _ (fun u hu => ?_) hz
  rw [← s.act]
  exact congrArg s.q (Subtype.ext (hh.2 u hu))

end Section

theorem section_exists (cell : BigCell d.weights) (up : (d.split V).Raises)
    (h : Link d V P Q) (hQ : Q ≤ d.W V (d.height μ))
    (hp : ¬ Occurs d V μ P) (hq : Occurs d V μ Q) :
    Nonempty (Section d V P Q μ) := by
  obtain ⟨hle,hs,e | ⟨a,ha,q,ho,hk,he⟩⟩ := h
  · exact (hp (e.symm ▸ hq)).elim
  let s : Section d V P Q a := ⟨hle,hs,ha,q,ho,hk,he⟩
  obtain ⟨x,hx,hn,hw⟩ := hq
  have hμ : μ = a := by
    by_contra hm
    exact hp ⟨x,s.top_eval cell up hQ (x := ⟨x,hx⟩) hw
      (s.vanishes_off hm hw),hn,hw⟩
  exact ⟨hμ.symm ▸ s⟩


end
end PhaseTwo.ABDegree
