import PhaseTwo.DefectGoodFixed
import CharTwo.HighestTransverse
import CharTwo.VertexHaarReverse
import Extension.Splitting
import CharTwo.DegreeTheorem

/-!
# A square test for left centralizer invariants

At every Borel point, the tangent directions of the left reduced centralizer
and the right Borel span the tangent space of G. Hence a function fixed by the
left centralizer and annihilated by right Lie B has vanishing derivatives at
all Borel points. Borel detection for the involution orbit gives global
vanishing, since each derivative is again left centralizer invariant.
-/

namespace PhaseTwo.DefectGood

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.AlgebraAction
open CharTwo.AffineGroup.Flag.Data CharTwo.Lattice
open CharTwo.Extension.Rigidity CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit
open CharTwo.Extension.Splitting
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {n : G.Point K} {a : A} {v : G.lie} {γ : F.P} {p : d.RootGroups}

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem centralizer_iff (hn : n * n = 1) (g : G.Point K) :
    g * n * g⁻¹ = n ↔ n * g * n = g := by
  rw [mul_inv_eq_iff_eq_mul,← eq_mul_inv_iff_mul_eq,inv_eq_of_mul_eq_one_right hn]
  exact eq_comm

theorem left_detect (red : G.Reductive) (p : d.RootGroups)
    (hJ : ∀ g : G.Point K, g * p.n * g⁻¹ = p.n → G.regularL g a = a)
    (ha : ∀ b ∈ F.plus, b.eval a = 0) : a = 0 := by
  let r : d.CascadeParameters := ⟨p.member⟩
  obtain ⟨hn,_,o,_⟩ := (d.degrees red).both r (r.negative red)
  let X := G.involutionAction red.smooth
  let y := involutionEval r.n hn
  have hJ' : G.σ a ∈ G.rightInvariants (X.stabilizer y) := by
    intro g hg
    change G.regularR g (G.σ a) = _
    rw [← G.regular_inv,hJ g ((mem_involution_stabilizer_iff red.smooth hn g).mp hg)]
  obtain ⟨u,hu⟩ := (AlgHom.mem_range _).mp (o.group.bounds.lower _ hJ')
  have hz : OrbitRow.middle red.tateEvaluation.toAlgHom u = 0 := by
    apply o.group.detects
    intro g hg
    change g.eval (X.pullOrbit y red.tateEvaluation.toAlgHom u) = 0
    rw [hu,map_pow,← Point.inv_eval,ha _ (F.plus.inv_mem hg),zero_pow (by decide : 2 ≠ 0)]
  let := red.domain
  apply G.involutive.injective
  rw [map_zero]
  apply eq_zero_of_pow_eq_zero (n := 2)
  rw [← hu]
  change X.orbitAt y (OrbitRow.middle red.tateEvaluation.toAlgHom u) = 0
  rw [hz,map_zero]

theorem borel_in_span (red : G.Reductive) (hs : p.RootSpaces) (hrank : d.RootRank)
    (U : Submodule K G.lie) (ht : subgroupLie F.T.τ.range ≤ U)
    (hp : ∀ γ (hγ : γ ∈ d.roots), (p.root γ hγ).plus.vector ∈ U) :
    subgroupLie F.plus ≤ U := by
  intro w hw
  apply d.weightProj_induction U
  intro μ
  by_cases hμ : μ = 0
  · subst μ
    exact ht (hrank.central _ (d.weightProj_weight _ _))
  by_cases hz : d.weightProj μ w = 0
  · rw [hz]; exact U.zero_mem
  rcases hs.support μ hμ _ hz (d.weightProj_weight μ w) with h | h
  · obtain ⟨c,hc⟩ := hs.plus _ h _ (d.weightProj_weight μ w)
    rw [hc]; exact U.smul_mem _ (hp μ h)
  · have he := Highest.borelLie_weightProj_neg_zero red F d hw h
    rw [neg_neg] at he
    exact (hz he).elim

theorem centralizer_borel_span (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap)
    (U : Submodule K G.lie) (hB : subgroupLie F.plus ≤ U)
    (hJ : ∀ {q : K → G.Point K} {w : G.lie}, HasVelocity q w →
      (∀ t, p.n * q t * p.n = q t) → w ∈ U) : ∀ v : G.lie, v ∈ U := by
  have ht : subgroupLie F.T.τ.range ≤ U := (Hull.lie_le (Highest.torus_le_plus F)).trans hB
  have hn : p.n * p.n = 1 := by
    nth_rw 1 [← (hs.support.strong p).n_inv]
    exact inv_mul_cancel _
  have hplus (γ : F.P) (r : d.Root γ) : r.plus.vector ∈ U :=
    hB (r.plus.vector_in fun t => (r.positive t).1)
  have hneg (γ : F.P) (hγ : γ ∈ d.roots) :
      ∃ r : d.Root γ, localAd p.n r.plus.vector ∈ U := by
    let fr := buildNCompatFrame p hs hnod hrank himp
    by_cases hγ' : d.w₀ γ = -γ
    · have ha : γ ∈ posNegatedRoots d := mem_posNegatedRoots.mpr ⟨hγ,hγ'⟩
      let r := fr.root γ ha
      have he := hJ (q_velocity hn hγ r (fr.compat γ ha)) ((fr.compat γ ha).q_comm hn hγ)
      have he' := U.sub_mem he (ht r.coroot_mem)
      rw [add_sub_cancel_right] at he'
      exact ⟨r,(U.add_mem_iff_right (hplus γ r)).mp he'⟩
    · let r := p.root γ hγ
      let q := r.plus
      let q' := Parameter.conjBy q p.n d.w₀.toLinearMap himp hn rfl
      have hv : localAd p.n q.vector = q'.vector := localAd_parameter_vector_inv hn (fun _ => rfl)
      have he := localAd_exchanged_SStar fr hs hnod hrank hex hw himp hγ hγ'
      refine ⟨r,?_⟩
      rw [show localAd p.n r.plus.vector = q'.vector from hv]
      exact (U.add_mem_iff_right (hplus γ r)).mp
        (hJ ((parameter_velocity q).mul (parameter_velocity q')) he.2.1)
  intro v
  obtain ⟨s,z,hz,he⟩ := F.T.ad_expansion v
  rw [← he]
  refine U.sum_mem fun μ hμ => ?_
  obtain ⟨hzμ,hne⟩ := hz μ hμ
  by_cases h0 : μ = 0
  · exact ht (hrank.central _ (h0 ▸ hzμ))
  rcases hs.support μ h0 _ hne hzμ with h | h
  · obtain ⟨c,hc⟩ := hs.plus _ h _ hzμ
    rw [hc]; exact U.smul_mem _ (hplus μ _)
  · have hwμ := w0_opposes hs hrank _ h
    rw [map_neg,neg_neg] at hwμ
    obtain ⟨r,hr⟩ := hneg _ hwμ
    have hz' : F.T.Weight (d.w₀ μ) (localAd p.n (z μ)) := himp.adjoint hzμ
    obtain ⟨c,hc⟩ := hrank.spans ((d.positive _).mp hwμ).1 r.plus.vector_weight
      (r.plus_vector hs.support hnod hwμ) hz'
    have hc' := congrArg (localAd p.n) hc
    rw [← localAd_mul,hn,localAd_one,map_smul] at hc'
    rw [hc']
    exact U.smul_mem _ hr

theorem exists_left_square (red : G.Reductive) (hs : p.RootSpaces) (hnod : d.NoDouble)
    (hrank : d.RootRank) (hex : d.Expansion) (hw : d.InvolutiveLongest)
    (himp : F.Implements p.n d.w₀.toLinearMap)
    (hJ : ∀ g : G.Point K, g * p.n * g⁻¹ = p.n → G.regularL g a = a)
    (ht : ∀ v ∈ subgroupLie F.T.τ.range, Cartier.field G v a = 0)
    (hp : ∀ γ (hγ : γ ∈ d.roots), Cartier.field G (p.root γ hγ).plus.vector a = 0) :
    ∃ b : A, b ^ 2 = a := by
  have sep := G.separating_of_smooth red.smooth
  have hn : p.n * p.n = 1 := by
    nth_rw 1 [← (hs.support.strong p).n_inv]
    exact inv_mul_cancel _
  let D : G.lie →ₗ[K] A := (Cartier.field G).flip a
  have hB : ∀ v ∈ subgroupLie F.plus, Cartier.field G v a = 0 :=
    fun _ hv => borel_in_span red hs hrank D.ker (fun _ => ht _) hp hv
  apply (mem_squares_iff (K := K) _).mp
  apply Cartier.smooth_square sep red.smooth
  intro v
  apply left_detect red p
  · intro g hg
    rw [← Cartier.commute sep,hJ g hg]
  intro g hg
  let x := G.regularR g a
  let M : G.lie →ₗ[K] K := G.ε.toLinearMap.comp
    ((Cartier.field G).flip x)
  have hM : ∀ w : G.lie, w ∈ M.ker := by
    apply centralizer_borel_span hs hnod hrank hex hw himp
    · intro w hw
      change G.ε (Cartier.field G w (G.regularR g a)) = 0
      have he := Cartier.conjugate g (localAd g⁻¹ w) a
      rw [← localAd_mul,mul_inv_cancel,localAd_one,
        hB _ (Highest.borelLie_localAd_mem F (F.plus.inv_mem hg) hw),map_zero] at he
      rw [← he,map_zero]
    · intro q w hv hq
      have hkill : Cartier.field G w (G.σ x) = 0 := by
        apply field_kill_velocity sep hv
        intro t
        rw [← G.regular_inv]
        unfold x
        rw [G.commutesLR,hJ _ ((centralizer_iff hn _).mpr (hq t))]
      change G.ε (Cartier.field G w x) = 0
      rw [Cartier.field_counit sep,← Cartier.tangent_inv,← Cartier.field_counit sep,hkill,map_zero]
  have he : G.ε (Cartier.field G (localAd g v) (G.regularR g a)) = 0 := hM _
  rw [← Cartier.conjugate,← G.regular_one,G.regular_right,one_mul] at he
  exact he

end
end PhaseTwo.DefectGood
