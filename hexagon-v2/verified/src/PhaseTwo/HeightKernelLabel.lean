import PhaseTwo.HeightKernelDifference
import PhaseTwo.ABDegreeExt

/-! # A geometric target label occurs in one degree and with multiplicity one -/

namespace PhaseTwo.HeightKernel
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Symbol CharTwo.AffineGroup.Flag.Data
open CharTwo.ExtensionA204.OrbitAndOrdinary
open LeviCheck _root_.PhaseTwo.ABDegree
set_option autoImplicit false
set_option maxHeartbeats 720000
variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {L : AffineGroup K A} {F : L.Flag} {d : F.Data}
    {V : L.Representation M} {Z : L.Representation N}
    {P Q S T U : Submodule K M} {α μ : F.P} {m : ℤ} {x y : M}
open CharTwo.Extension.ConstantRees CharTwo.Extension.TangentAndRees
open scoped Classical
variable [CharP K 2] [Algebra.FiniteType K A]
    (red : L.Reductive) (d : F.Data)


include red in
theorem highest_of_top {V : L.Representation M} (x : topWeight d V S μ) :
    d.weights.Highest V.onPoints μ x.val := by
  let o := d.orderSectionData red
  have ht := (d.split V).proj_highest
    ((o.parameters.contracts o.positive).rational V).1 x.property.1.2 (show d.height μ = _ from rfl)
  rwa [(d.split V).proj_same x.property.2] at ht

theorem projector_highest {x : Untwist K L.FirstExt}
    (hx : d.weights.Highest (L.extUntwist red.smooth).rep.onPoints μ x) (q : ℕ) :
    d.weights.Highest (L.extUntwist red.smooth).rep.onPoints μ (projector L q x) := by
  let r := retract_ext red q
  refine ⟨weight_map (d := d) (V := (L.extUntwist red.smooth).rep)
    (Z := (L.extUntwist red.smooth).rep) (f := projector L q) r.act hx.1,?_⟩
  intro g hg
  rw [← r.act,hx.2 g hg]

theorem highest_homogeneous {x : Untwist K L.FirstExt}
    (hx : d.weights.Highest (L.extUntwist red.smooth).rep.onPoints μ x)
    {q : ℕ} (hq : d.degree μ = q) : x ∈ piece L q := by
  obtain ⟨S,hs⟩ := (firstExtNatGrading L).decompose x.val
  have h : ∑ n ∈ S, projector L n x = x := hs
  rw [← h]
  apply Submodule.sum_mem
  intro n _
  by_cases hz : projector L n x = 0
  · rw [hz]
    exact (piece L q).zero_mem
  have hn := (d.ext_highest_labels red (projector_mem L n x) hz (projector_highest red d hx n)).2.1
  rw [show n = q by omega]
  exact projector_mem L q x

include red in
theorem upper_line {B : Type} [CommRing B] [Algebra K B] (X : L.AlgebraAction B)
    (T : Submodule K B) (u : d.UpperIso X) (i : d.Λ)
    (ht : (u.monomial i 1).val ∈ T)
    (hw : (u.monomial i 1).val ∈ d.W X.rep (d.height i.val)) :
    multiplicity d X.rep T i.val = 1 := by
  let z := (u.monomial i 1).val
  have hn : z ≠ 0 := u.monomial_ne i one_ne_zero
  have he : topWeight d X.rep T i.val = Submodule.span K {z} := by
    refine le_antisymm (fun x hx => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ⟨⟨ht,hw⟩,u.monomial_weight i 1⟩)
    have h := highest_of_top red d (⟨x,hx⟩ : topWeight d X.rep T i.val)
    let y : X.upperFixed F := ⟨x,fun g hg => (X.act_rep g x).symm.trans (h.2 g hg)⟩
    refine Submodule.mem_span_singleton.mpr ⟨(u.equiv y).coeff i,?_⟩
    have hp := u.projected y i
    rw [← u.monomial_smul] at hp
    exact hp.symm.trans ((d.split X.rep).proj_same hx.2)
  rw [multiplicity,he]
  exact finrank_span_singleton hn

theorem target_line {q : ℕ} (hμ : μ ∈ d.Λ) (hq : d.degree μ = q) :
    multiplicity d (L.extUntwist red.smooth).rep (piece L q) μ = 1 := by
  obtain ⟨u⟩ := ((d.schemeWeights_iff red (L.extUntwist red.smooth)).mp (d.ext_weights red)).upper
  let i : d.Λ := ⟨μ,hμ⟩
  have hh := u.monomial_highest i 1
  have ht := highest_homogeneous red d hh hq
  have hn := u.monomial_ne i one_ne_zero
  exact upper_line red d (L.extUntwist red.smooth) (piece L q) u i ht
    (d.ext_highest_labels red ht hn hh).2.2.1

def targetCount (d : F.Data) (q : ℕ) (μ : F.P) : ℕ :=
  if μ ∈ d.Λ ∧ d.degree μ = q then 1 else 0

theorem target_count (q : ℕ) (μ : F.P) :
    multiplicity d (L.extUntwist red.smooth).rep (piece L q) μ = targetCount d q μ := by
  unfold targetCount
  split
  · next h => exact target_line red d h.1 h.2
  next hn =>
    have hz : topWeight d (L.extUntwist red.smooth).rep (piece L q) μ = ⊥ := by
      apply eq_bot_iff.mpr
      intro x hx
      rw [Submodule.mem_bot]
      by_contra h
      have hl := d.ext_highest_labels red hx.1.1 h
        (highest_of_top red d (⟨x,hx⟩ : topWeight d (L.extUntwist red.smooth).rep (piece L q) μ))
      exact hn ⟨hl.1,hl.2.1⟩
    rw [multiplicity,hz]
    simp


end
end PhaseTwo.HeightKernel
