import PhaseTwo.ACGenerators

/-! # Detection on the torus for an invariant space of tangents -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


structure ChecksTorus (d : F.Data) (H : Submodule K G.lie) : Prop where
  stable : ∀ (g : G.Point K) {v : G.lie}, v ∈ H → localAd g v ∈ H
  torus : ∀ {v : G.lie}, v ∈ H → v ∈ subgroupLie F.T.τ.range → v = 0

variable {H : Submodule K G.lie}

omit [Algebra.FiniteType K A] in
theorem ChecksTorus.pair (h : ChecksTorus d H) (ho : OddCoroots d)
    (ha : a ∈ d.roots) (R : d.Root a)
    (hp : R.plus.vector ∈ H) (hm : R.minus.vector ∈ H) : False := by
  have hc : R.corootTangent ∈ H :=
    H.add_mem (H.add_mem (h.stable R.n hp) (h.stable (R.plus.u 1) hm)) hp
  obtain ⟨b,hb⟩ := ho _ ha
  apply R.coroot_ne (b := b) _ (h.torus hc R.coroot_mem)
  obtain ⟨z,hz⟩ := hb
  have h₂ : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [hz,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,h₂,zero_mul,zero_add]
  exact one_ne_zero

theorem ChecksTorus.root (h : ChecksTorus d H) (red : G.Reductive) (ho : OddCoroots d)
    (rank : d.RootRank) (hd : d.NoDouble) (ha : a ∈ d.roots)
    {v : G.lie} (hv : v ∈ H) (hn : v ≠ 0)
    (hw : F.T.Weight a v ∨ F.T.Weight (-a) v) : False := by
  let := red.domain
  let r := (rank.rootGroups hd).root a ha
  have hp : ∃ x : G.lie, x ∈ H ∧ x ≠ 0 ∧ F.T.Weight a x := by
    rcases hw with h₁ | h₂
    · exact ⟨v,hv,hn,h₁⟩
    refine ⟨localAd r.n v,h.stable _ hv,(localAdEquiv r.n).map_ne_zero_iff.mpr hn,?_⟩
    simpa only [map_neg,d.reflection_neg a ha,neg_neg] using r.implements.adjoint h₂
  obtain ⟨x,hx,hne,hwt⟩ := hp
  have hy := r.implements.adjoint hwt
  rw [d.reflection_neg a ha] at hy
  have han := (d.positive a).mp ha |>.1
  obtain ⟨c,hc⟩ := rank.spans han hwt hne r.plus.vector_weight
  obtain ⟨z,hz⟩ := rank.spans (neg_ne_zero.mpr han) hy
    ((localAdEquiv r.n).map_ne_zero_iff.mpr hne) r.minus.vector_weight
  refine h.pair ho ha r ?_ ?_
  · rw [hc]; exact H.smul_mem _ hx
  · rw [hz]; exact H.smul_mem _ (h.stable _ hx)

theorem ChecksTorus.zero (h : ChecksTorus d H) (red : G.Reductive)
    (hsat : SimpleSaturated d) {v : G.lie} (hv : v ∈ H) : v = 0 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  obtain ⟨w⟩ := oddWeights_iff_saturated.mpr hsat
  have ho := w.oddCoroots rank.support hd
  change v ∈ (⊥ : Submodule K G.lie)
  apply d.weightProj_induction
  intro a
  rw [Submodule.mem_bot]
  have hmem : d.weightProj a v ∈ H :=
    d.adSplit.proj_mem (S := H) (fun t _ _ ht => h.stable t ht) hv a
  have hw := d.weightProj_weight a v
  by_cases ha : a = 0
  · rw [ha] at hw hmem ⊢
    exact h.torus hmem (rank.central _ hw)
  by_contra hn
  rcases rank.support a ha _ hn hw with hp|hm
  · exact h.root red ho rank hd hp hmem hn (.inl hw)
  · exact h.root red ho rank hd hm hmem hn (.inr (by rwa [neg_neg]))

def Blind (p : Generators G) (v : G.lie) : Prop :=
  (∀ a, p.Fixed a → v.val.lin a = 0) ∧
  (∀ f, p.Column f → ∀ i, v.val.lin (f i) = 0)

def Visible (p : Generators G) (f : A) : Prop :=
  ∀ v : G.lie, Blind p v → ∀ g h : G.Point K, v.val.lin (shift f g h) = 0

def invisible (p : Generators G) : Submodule K G.lie where
  carrier := {v | ∀ f : A, Visible p f → ∀ g h : G.Point K, v.val.lin (shift f g h) = 0}
  zero_mem' := fun _ _ _ _ => rfl
  add_mem' := by
    intro v w hv hw f hf g h
    change v.val.lin _ + w.val.lin _ = 0
    rw [hv f hf,hw f hf,add_zero]
  smul_mem' := by
    intro c v hv f hf g h
    change c • v.val.lin _ = 0
    rw [hv f hf,smul_zero]

variable {p : Generators G} {v : G.lie}

theorem invisible_stable (red : G.Reductive) (g : G.Point K)
    (hv : v ∈ invisible p) : localAd g v ∈ invisible p := by
  intro f hf u w
  have he : (AffineGroup.conjugate g⁻¹).pull (shift f u w) = shift f (u*g) (g⁻¹*w) := by
    apply G.separating_of_smooth red.smooth
    intro t
    rw [localAd_pull,shift_eval,shift_eval]
    simp only [mul_assoc]
  rw [localAd,Hom.tangent_apply,he]
  exact hv f hf _ _

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem invisible_kills (hv : v ∈ invisible p) (ht : v ∈ subgroupLie F.T.τ.range)
    {f : A} (hf : F.Minor lam f) (hf' : Visible p f) {w : Module.End ℤ F.P}
    (hw : w ∈ d.reflections) : F.T.dChar (w lam) v = 0 := by
  obtain ⟨g,hg⟩ := d.reflections_normalize hw
  have he : F.T.dChar (-(w lam)) v = v.val.lin (shift f g⁻¹ g) := by
    apply F.T.dChar_eq ht
    intro t
    obtain ⟨u,hu,he⟩ := hg t
    rw [shift_eval,hu,← one_mul (F.T.τ u),minor_torus hf,Point.one_eval,
      Algebra.algebraMap_self_apply,hf.norm,mul_one,character_neg,character_neg,he]
  rw [F.T.dChar_neg ht,hv f hf',neg_eq_zero] at he
  exact he

end
end CharTwo.PhaseTwo.AC
