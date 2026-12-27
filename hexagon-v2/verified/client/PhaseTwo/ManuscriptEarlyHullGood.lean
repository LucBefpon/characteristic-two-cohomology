import PhaseTwo.ManuscriptEarlyHullLift

/-! # The equality case of the Grosshans inclusion in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

open PhaseTwo.ABDegree
variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)

include red in
theorem section_preimage (hs : Series d V ⊥ P) (s : Section d V P Q a)
    (h : d.height a = m) (f : d.nabla a) :
    ∃ z : Q, z.val ∈ d.W V m ∧ s.q z = f := by
  let q := d.orderSectionData red
  obtain ⟨y,hy⟩ := s.onto f
  obtain ⟨u,hu,hu'⟩ := section_lift q.big (q.parameters.contracts q.positive) hs s h.le y.property
  let t : Q := ⟨u,s.le hu⟩
  have hk : s.q t = 0 := (s.ker t).mpr hu
  refine ⟨y-t,?_,?_⟩
  · change y.val - u ∈ _
    exact hu'
  · rw [map_sub,hy,hk,sub_zero]

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem projected_at_one (s : Section d V P Q a) (z : Q) (g : G.Point K) :
    s.atOne ⟨_,value_mem (d := d) s.stable z.property a g⟩ = (s.q z).val g := by
  let y : Q := ⟨V.onPoints g⁻¹ z.val,s.stable _ _ z.property⟩
  refine (s.eval_proj y).trans ?_
  rw [show s.q y = _ from s.act g⁻¹ z,inducedAct_apply,inv_inv,mul_one]

include red in
theorem prior_other (s : Section d V P Q a) (v : M) (hv : v ∈ Q)
    (hw : v ∈ Highest d V b) (hne : b ≠ a) : v ∈ P := by
  let q := d.orderSectionData red
  exact eval_zero q.big (q.parameters.contracts q.positive) s
    (μ := b) ⟨v,⟨hv,hw.1.2⟩,hw.2⟩ (s.vanishes_off hne hw.2)

include red in
theorem prior_error {i : Label d m} (s : Section d V P Q i.val) (z : Q)
    (hz : z.val ∈ d.W V m) (v : Highest d V i.val) (hv : v.val ∈ Q)
    (f : d.nabla i.val) (he : s.q z = s.atOne ⟨v.val,hv⟩ • f)
    (j : Label d m) (g : G.Point K) :
    value d V j.val g z.val - (if j.val = i.val then f.val g • v.val else 0) ∈ P := by
  let q := d.orderSectionData red
  have hm := value_mem (d := d) s.stable z.property j.val g
  have h' : z.val ∈ d.W V (d.height j.val) := by rw [j.property]; exact hz
  have ht := value_highest h' g
  by_cases hj : j.val = i.val
  · have hji := Subtype.ext hj
    subst j
    rw [ite_eq_left rfl]
    let p : Q := ⟨_,hm⟩
    let t := p - f.val g • (⟨v.val,hv⟩ : Q)
    have htop : t.val ∈ Highest d V i.val :=
      Submodule.sub_mem _ ht (Submodule.smul_mem _ _ v.property)
    apply eval_zero q.big (q.parameters.contracts q.positive) s (μ := i.val)
      ⟨t.val,⟨t.property,htop.1.2⟩,htop.2⟩
    change s.atOne t = 0
    rw [show t = _ from rfl,map_sub,map_smul,show s.atOne p = _ from projected_at_one s z g,
      he,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]
  rw [ite_eq_right hj,sub_zero]
  exact prior_other red s _ hm ht hj

include red in
theorem extend_full (hs : Series d V ⊥ P) (hp : Full d V P) (s : Section d V P Q a) :
    Full d V Q := by
  intro m i v hv htop f
  by_cases he : i.val = a
  · subst a
    let v' : Highest d V i.val := ⟨v,htop⟩
    obtain ⟨z,hz,hf⟩ := section_preimage red hs s i.property (s.atOne ⟨v,hv⟩ • f)
    let z' : d.W V m := ⟨_,hz⟩
    let t := rows red d V m z' + (-1:K) •
      DirectSum.lof K _ (Factor d V) i (f ⊗ₜ[K] v')
    have ht (j : Label d m) (g : G.Point K) : read j g t =
        value d V j.val g z.val - (if j.val = i.val then f.val g • v else 0) := by
      dsimp only [t]
      rw [map_add,map_smul,neg_one_smul,← sub_eq_add_neg,read_rows,read_pure]
    obtain ⟨y,hy,hty⟩ := lift_row red (hp m) t (fun j g =>
      (ht j g).symm ▸ prior_error red s z hz v' hv f hf j g)
    refine ⟨z.val-y.val,Q.sub_mem z.property (s.le hy),Submodule.sub_mem _ hz y.property,
      fun j g => ?_⟩
    rw [map_sub,← read_rows red j y,hty,ht,sub_sub_cancel]
  obtain ⟨x,hx,h⟩ := hp m i v (prior_other red s v hv htop he) htop f
  exact ⟨x,s.le hx,h⟩

include red in
theorem series_full (h : Series d V ⊥ S) : Full d V S := by
  apply series_induction (C := Full d V) h
  · intro m i v hv _ f
    rw [Submodule.mem_bot] at hv
    subst v
    exact ⟨0,Submodule.zero_mem _,single_zero V i f⟩
  rintro P Q hs hp ⟨hle,hst,he|⟨a,ha,q,ho,hk,hq⟩⟩
  · exact he ▸ hp
  exact extend_full red hs hp (a := a) ⟨hle,hst,ha,q,ho,hk,hq⟩

include red in
theorem good_full (J : GoodFiltrationSub d V S) : Full d V S := by
  intro m i v hv htop f
  obtain ⟨n,hn⟩ := J.exhaustive v hv
  obtain ⟨x,hx,h⟩ := series_full red (stage_series J n) m i v hn htop f
  exact ⟨x,J.le n hx,h⟩

theorem lemma3_1_iso (J : GoodFiltrationSub d V ⊤) (m : ℤ) :
    Function.Bijective (inclusion red d V m) :=
  ⟨lemma3_1_inclusion red d V m,onto_of_full red (good_full red J) m⟩

end
end PhaseTwo.Manuscript.Hull
