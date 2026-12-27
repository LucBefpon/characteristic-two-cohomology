import JointEightDense
import PhaseTwo.ManuscriptEarlyTateBasis
import PhaseTwo.ManuscriptGorensteinRoots
import PhaseTwo.RepTorus

/-!
# The dense trace frame at a specified mark

The atlas open uses j. The trace chart uses inversion followed by right
translations, so its coordinate pullback is σ ∘ j. Keep the multiplier
and the generator before applying the chart extension theorem.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding PhaseTwo.Manuscript.PeterWeyl
open QuotAtlas
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 170000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

theorem spaces (red : G.Reductive) (p : d.RootGroups) : p.RootSpaces := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  exact rank.rootSpaces p.root hd

/-- The frame can be constructed in the inverse of the very chart
whose uninverted map defines the source open. -/
theorem frame_at (red : G.Reductive) (p : d.RootGroups) (hn : p.n ^ 2 = 1) :
    ∃ (C : Untwist K G.T →+ Untwist K G.T) (v z : Untwist K G.T),
      Frame p (G.tateUntwist red.smooth) (G.σ.comp (tateRoot red hn)) C v z := by
  let := red.domain
  let := finite_untwist_tate red p
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let q : d.SectionData := { d.orderSectionData red with parameters := p }
  obtain ⟨C,hC,hg⟩ := invariant_tate red d
  exact construct_frame red q (inverse_chart red p hn) (spaces red p) rank hd hC hg

variable {p : d.RootGroups} {red : G.Reductive} {j : Untwist K G.T →ₐ[K] A}
    {C : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}

/-- No new choice of the coordinate splitting is made here. -/
theorem frame_charts (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    OnCharts d (G.tateUntwist red.smooth) (sectionMap C z) := by
  let R := Untwist K G.T
  let := red.domain
  let : IsDomain R := Function.Injective.isDomain j f.chart.inj
  let : CharP R 2 := charP_of_injective_algebraMap (algebraMap K R).injective 2
  let : Algebra.FiniteType K R := finite_untwist_tate red p
  let := Algebra.FiniteType.isNoetherianRing K R
  let : IsIntegrallyClosed R := ((CharTwo.theoremA K).at_group G red).tate_ring.normal
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let q := d.orderSectionData red
  have h := f.canonical q.separates f.roots hd q.opposes (f.roots.longest rank.central)
  exact onCharts h f.common fun _ _ _ _ _ _ => f.compatible red

theorem frame_highest (f : Frame p (G.tateUntwist red.smooth) j C v z) :
    d.weights.Highest (G.tateUntwist red.smooth).rep.onPoints d.rootSum v := by
  refine ⟨(d.eig_iff _).mpr fun t => ?_,fun u hu => ?_⟩
  · rw [act_rep]
    exact f.chart.inj (by rw [f.chart.act,f.weight,map_smul])
  rw [act_rep]
  exact f.chart.inj (by rw [f.chart.act,f.high u hu])

/-- In the manuscript notation this label is 2ρ. -/
theorem sum_label (red : G.Reductive) (d : F.Data) :
    d.rootSum ∈ d.Λ ∧ d.degree d.rootSum = d.D := by
  let q := d.orderSectionData red
  have h := (root_structure K G red F d).1.support
  exact ⟨(regularWeight h.signed q.opposes).property,
    regularWeight_degree h q.opposes q.expansion q.representative.involutive⟩

theorem half_label (red : G.Reductive) {ρ : F.P} (hρ : ρ + ρ = d.rootSum) :
    ρ ∈ d.Λ ∧ 2 * d.degree ρ = d.D := by
  obtain ⟨hm,he⟩ := sum_label red d
  rw [← hρ,d.degree_add] at he
  rw [← hρ,d.mem_Λ,map_add,neg_add] at hm
  refine ⟨(d.mem_Λ _).mpr ⟨?_,?_⟩,by omega⟩
  · apply smul_right_injective F.P (by decide : (2 : ℤ) ≠ 0)
    dsimp only
    rw [two_smul,two_smul]
    exact hm.1
  intro a ha
  have h := hm.2 a ha
  rw [add_pair] at h
  omega

theorem half_exists (hs : PhaseTwo.DerivedCover.Semisimple G)
    (hc : PhaseTwo.DerivedCover.SimplyConnected G) (d : F.Data) :
    ∃ i : d.Λ, i.val + i.val = d.rootSum ∧ 2 * d.degree i.val = d.D := by
  obtain ⟨ρ,hρ⟩ := PhaseTwo.ManuscriptGorenstein.half_sum hs hc d
  rw [two_smul] at hρ
  obtain ⟨hm,hd⟩ := half_label (d := d) hs.reductive hρ
  exact ⟨⟨ρ,hm⟩,hρ,hd⟩

/-- The normalized extremal coefficient, on the untwisted Tate ring. -/
abbrev high (red : G.Reductive) (p : d.RootGroups) (i : d.Λ) : Untwist K G.T :=
  (coefficientClass red ⟨p.member⟩ i).val

theorem high_spec (red : G.Reductive) (p : d.RootGroups) (i : d.Λ) :
    high red p i ≠ 0 ∧
      d.weights.Highest (G.tateUntwist red.smooth).rep.onPoints i.val (high red p i) :=
  ⟨coefficient_nonzero red ⟨p.member⟩ i,coefficient_weight red ⟨p.member⟩ i,
    fun u hu => (act_rep _ _ _).trans ((coefficientClass red ⟨p.member⟩ i).property u hu)⟩

theorem high_one (red : G.Reductive) (p : d.RootGroups) (hn : p.n ^ 2 = 1) (i : d.Λ) :
    (1 : G.Point K).eval (tateRoot red hn (high red p i)) = 1 := by
  let r : d.CascadeParameters := ⟨p.member⟩
  have h := tate_square red hn (1 : G.Point K) (high red p i)
  rw [AlgHom.comp_apply,orbitAt_eval,inv_one,act_one,AlgHom.id_apply] at h
  change _ = p.n.eval (CharTwo.Highest.extremalCoeff red F d r i.val i.property.2) at h
  apply frobenius_inj K 2
  rw [frobenius_def,frobenius_def,h,one_pow]
  exact CharTwo.Highest.extremalCoeff_at_n red F d r i.val i.property.2

/-- The minus sign here is for the original left action on the open. -/
theorem high_cell (red : G.Reductive) (p : d.RootGroups) (hn : p.n ^ 2 = 1) (i : d.Λ)
    (u : G.Point K) (hu : u ∈ F.U) (t : TorusPoints K F.rank) :
    (u * F.T.τ t).eval (tateRoot red hn (high red p i)) = (character (-i.val) t : K) := by
  let j := tateRoot red hn
  let X := G.tateUntwist red.smooth
  let a := high red p i
  have ha := (high_spec red p i).2
  have he (g : G.Point K) : j (X.act g a) = G.regularL g (j a) :=
    orbitRoot_act _ _ _ red.smooth G.tateAction (G.tate_factors red.smooth)
      (G.evalT_rational red.smooth) g a
  have hw : X.act (F.T.τ t⁻¹) a = (character i.val t⁻¹ : K) • a :=
    (X.act_rep _ _).symm.trans ((d.eig_iff _).mp ha.1 _)
  have hu' : X.act u⁻¹ a = a :=
    (X.act_rep _ _).symm.trans (ha.2 _ (unipotents_inv hu))
  have hv := congrArg (fun b => G.regular b 1) (he (u * F.T.τ t)⁻¹)
  rw [G.regular_left,inv_inv,mul_one,G.regular_apply,G.regular_apply,mul_inv_rev,
    ← map_inv,X.act_mul,AlgHom.comp_apply,hu',hw,map_smul,map_smul,smul_eq_mul,
    show (1 : G.Point K).eval (j a) = 1 from high_one red p hn i,mul_one,character_inv] at hv
  exact hv.symm.trans (congrArg Units.val (character_neg _ _).symm)

#print axioms frame_at
#print axioms frame_charts
#print axioms half_exists
#print axioms high_cell
end EveCartier
end
