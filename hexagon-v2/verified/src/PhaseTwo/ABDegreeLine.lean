import PhaseTwo.ABDegreeSection

/-! # Extending the earliest occurrence of a maximal weight -/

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


namespace Section
variable (s : Section d V P Q μ)

def atOne : Q →ₗ[K] K :=
  (LinearMap.proj (1 : L.Point K)).comp ((d.nabla μ).subtype.comp s.q)

variable (cell : BigCell d.weights) (up : (d.split V).Raises)
    (hQ : Q ≤ d.W V (d.height μ)) (hp : ¬ Occurs d V μ P)

include cell up hQ hp

theorem normalized (hq : Occurs d V μ Q) :
    ∃ y : Q, y.val ∈ d.weight V μ ∧ s.atOne y = 1 := by
  obtain ⟨x,hx,hn,hw⟩ := hq
  let z : Q := ⟨x,hx⟩
  have h : s.atOne z ≠ 0 := fun he =>
    hp ⟨x,s.top_eval cell up hQ (x := z) hw he,hn,hw⟩
  refine ⟨(s.atOne z)⁻¹ • z,Submodule.smul_mem _ _ hw,?_⟩
  rw [map_smul,smul_eq_mul,inv_mul_cancel₀ h]

/-- At the first occurrence, the whole maximal weight space is a line.
Evaluation in the section is its coordinate. -/
theorem proj_line (y : Q) (hy : y.val ∈ d.weight V μ) (he : s.atOne y = 1) (x : Q) :
    (d.split V).proj μ x.val = s.atOne x • y.val := by
  let z : Q := ⟨(d.split V).proj μ x.val,
    (d.split V).proj_mem (fun t _ => s.stable t) x.property μ⟩
  let t := z - s.atOne x • y
  have hw : t.val ∈ d.weight V μ :=
    Submodule.sub_mem _ ((d.split V).weight_proj _ _) (Submodule.smul_mem _ _ hy)
  have ha : s.atOne t = 0 := by
    have hv : s.atOne z = s.atOne x := s.eval_proj x
    rw [show t = _ from rfl,map_sub,map_smul,he,hv,smul_eq_mul,mul_one,sub_self]
  have ht : t.val ∈ P := s.top_eval cell up hQ hw ha
  have hz : t.val = 0 := by
    by_contra hn
    exact hp ⟨_,ht,hn,hw⟩
  exact sub_eq_zero.mp hz

/-- Any functional normalized on that line extends the quotient map by
its matrix coefficient, regardless of its values on the other weights. -/
theorem extend_matrix (y : Q) (hy : y.val ∈ d.weight V μ) (he : s.atOne y = 1)
    (f : M →ₗ[K] K) (hf : f y.val = 1) (x : Q) :
    (d.split V).matrix f μ x.val = (s.q x).val := by
  funext g
  let z : Q := ⟨V.onPoints g⁻¹ x.val,s.stable g⁻¹ _ x.property⟩
  rw [Weights.Split.matrix_apply]
  change f ((d.split V).proj μ z.val) = (s.q x).val g
  rw [s.proj_line cell up hQ hp y hy he z,map_smul,hf,smul_eq_mul,mul_one]
  change (s.q ⟨V.onPoints g⁻¹ x.val,_⟩).val 1 = _
  rw [s.act,inducedAct_apply,inv_inv,mul_one]

end Section


end
end PhaseTwo.ABDegree
