import PhaseTwo.ACMinor

/-!
# Reduction of the isomorphism theorem to a lattice calculation

For a fixed flag take the annihilator of the derivatives of all two-sided translates
of the natural minors. This space is stable under the adjoint action. Its toral
part vanishes once the Weyl translates of the corresponding weights span modulo two.
A nonzero root space in the annihilator would force its coroot tangent there as well.
-/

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

def annihilator (d : F.Data) : Submodule K G.lie where
  carrier := {v | ∀ (lam : F.P) (r : ℕ), Natural d lam r →
    ∀ f : A, F.Minor lam f → ∀ g h : G.Point K, v.val.lin (shift f g h) = 0}
  zero_mem' := fun _ _ _ _ _ _ _ => rfl
  add_mem' := by
    intro v w hv hw i r hi f hf g h
    change v.val.lin _ + w.val.lin _ = 0
    rw [hv i r hi f hf, hw i r hi f hf, add_zero]
  smul_mem' := by
    intro c v hv i r hi f hf g h
    change c • v.val.lin _ = 0
    rw [hv i r hi f hf, smul_zero]

theorem annihilator_invariant (red : G.Reductive) (g : G.Point K) {v : G.lie}
    (hv : v ∈ annihilator d) : localAd g v ∈ annihilator d := by
  intro i r hi f hf u w
  have he : (AffineGroup.conjugate g⁻¹).pull (shift f u w) = shift f (u*g) (g⁻¹*w) := by
    apply G.separating_of_smooth red.smooth
    intro t
    rw [localAd_pull,shift_eval,shift_eval]
    simp only [mul_assoc]
  rw [localAd,Hom.tangent_apply, he]
  exact hv i r hi f hf _ _

theorem annihilator_weight (red : G.Reductive) {v : G.lie} (hv : v ∈ annihilator d)
    (a : F.P) : d.weightProj a v ∈ annihilator d := by
  exact d.adSplit.proj_mem (S := annihilator d)
    (fun t _ _ ht => annihilator_invariant red t ht) hv a

theorem annihilator_toral (red : G.Reductive) {v : G.lie} (hv : v ∈ annihilator d)
    (ht : v ∈ subgroupLie F.T.τ.range) {r : ℕ} (hn : Natural d lam r)
    {w : Module.End ℤ F.P} (hw : w ∈ d.reflections) : F.T.dChar (w lam) v = 0 := by
  obtain ⟨g,hg⟩ := d.reflections_normalize hw
  let f := principalMinor red F d lam hn.1
  have hf : F.Minor lam f := principalMinor_spec red F d lam hn.1
  have he : F.T.dChar (-(w lam)) v = v.val.lin (shift f g⁻¹ g) := by
    apply F.T.dChar_eq ht
    intro t
    obtain ⟨u,hu,he⟩ := hg t
    rw [shift_eval,hu,← one_mul (F.T.τ u),minor_torus hf,Point.one_eval,
      Algebra.algebraMap_self_apply,hf.norm,mul_one,character_neg,character_neg,he]
  rw [F.T.dChar_neg ht,hv lam r hn f hf,neg_eq_zero] at he
  exact he

/-- The order-two test on the cocharacter lattice. -/
def OddCoroots (d : F.Data) : Prop :=
  ∀ a ∈ d.roots, ∃ b : F.P, Odd (Lattice.pair b (d.coroot a))

/-- Separation on the torus by the Weyl orbits of the selected weights. -/
def ToralTest (d : F.Data) : Prop :=
  ∀ χ : F.P →+ K,
    (∀ (lam : F.P) (r : ℕ), Natural d lam r →
      ∀ w ∈ d.reflections, χ (w lam) = 0) → ∀ a : F.P, χ a = 0

theorem annihilator_torus_zero (red : G.Reductive) (h : ToralTest d)
    {v : G.lie} (hv : v ∈ annihilator d) (ht : v ∈ subgroupLie F.T.τ.range) : v = 0 := by
  let χ : F.P →+ K :=
    { toFun := fun a => F.T.dChar a v
      map_zero' := F.T.dChar_zero ht
      map_add' := F.T.dChar_add ht }
  exact F.T.dChar_detect ht (h χ fun _ _ hn _ hw => annihilator_toral red hv ht hn hw)

theorem annihilator_pair (red : G.Reductive) (h : ToralTest d) (ho : OddCoroots d)
    (ha : a ∈ d.roots) (R : d.Root a)
    (hp : R.plus.vector ∈ annihilator d) (hm : R.minus.vector ∈ annihilator d) : False := by
  have hc : R.corootTangent ∈ annihilator d :=
    (annihilator d).add_mem ((annihilator d).add_mem
      (annihilator_invariant red R.n hp) (annihilator_invariant red (R.plus.u 1) hm)) hp
  obtain ⟨b,hb⟩ := ho _ ha
  apply R.coroot_ne (b := b) _ (annihilator_torus_zero red h hc R.coroot_mem)
  obtain ⟨z,hz⟩ := hb
  have h₂ : (2 : K) = 0 := CharP.cast_eq_zero K 2
  rw [hz,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_one,h₂,zero_mul,zero_add]
  exact one_ne_zero

theorem annihilator_root (red : G.Reductive) (h : ToralTest d) (ho : OddCoroots d)
    (rank : d.RootRank) (hd : d.NoDouble) (ha : a ∈ d.roots)
    {v : G.lie} (hv : v ∈ annihilator d) (hn : v ≠ 0)
    (hw : F.T.Weight a v ∨ F.T.Weight (-a) v) : False := by
  let := red.domain
  let r := (rank.rootGroups hd).root a ha
  have hp : ∃ x : G.lie, x ∈ annihilator d ∧ x ≠ 0 ∧ F.T.Weight a x := by
    rcases hw with h₁ | h₂
    · exact ⟨v,hv,hn,h₁⟩
    refine ⟨localAd r.n v, annihilator_invariant red _ hv,
      (localAdEquiv r.n).map_ne_zero_iff.mpr hn,?_⟩
    simpa only [map_neg,d.reflection_neg a ha,neg_neg] using r.implements.adjoint h₂
  obtain ⟨x,hx,hne,hwt⟩ := hp
  have hy := r.implements.adjoint hwt
  rw [d.reflection_neg a ha] at hy
  have han := (d.positive a).mp ha |>.1
  obtain ⟨c,hc⟩ := rank.spans han hwt hne r.plus.vector_weight
  obtain ⟨z,hz⟩ := rank.spans (neg_ne_zero.mpr han) hy
    ((localAdEquiv r.n).map_ne_zero_iff.mpr hne) r.minus.vector_weight
  refine annihilator_pair red h ho ha r ?_ ?_
  · rw [hc]; exact (annihilator d).smul_mem _ hx
  · rw [hz]; exact (annihilator d).smul_mem _ (annihilator_invariant red _ hx)

theorem annihilator_zero (red : G.Reductive) (h : ToralTest d) (ho : OddCoroots d)
    {v : G.lie} (hv : v ∈ annihilator d) : v = 0 := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  change v ∈ (⊥ : Submodule K G.lie)
  apply d.weightProj_induction
  intro a
  rw [Submodule.mem_bot]
  have hmem := annihilator_weight red hv a
  have hw := d.weightProj_weight a v
  by_cases ha : a = 0
  · rw [ha] at hw hmem ⊢
    exact annihilator_torus_zero red h hmem (rank.central _ hw)
  by_contra hn
  rcases rank.support a ha _ hn hw with hp|hm
  · exact annihilator_root red h ho rank hd hp hmem hn (.inl hw)
  · exact annihilator_root red h ho rank hd hm hmem hn (.inr (by rwa [neg_neg]))

/-- Geometric implication of the two integral root-datum tests. -/
theorem iso_of_toral_test (red : G.Reductive) (hi : CascadeCorootsMod2Indep red)
    (h : ToralTest d) (ho : OddCoroots d) : ExpIsVarietyIso red := by
  apply PowerSpanning.iso
  intro y _ v hv
  apply annihilator_zero red h ho
  intro lam r hn f hf g u
  exact kill_minor red hi y v hv hf hn g u

end
end CharTwo.PhaseTwo.AC
