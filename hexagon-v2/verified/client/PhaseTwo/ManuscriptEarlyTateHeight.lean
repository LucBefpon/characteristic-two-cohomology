import PhaseTwo.ManuscriptEarlyTateStage
import CharTwo.SymbolIndexWeights
import CharTwo.SymbolBiOrderGood

/-!
# The exact Tate filtration and its dimension, Proposition 3.5

The map from the Tate quotient of the printed stage is injective.
After untwisting its image is the intrinsic height filtration.
-/

namespace PhaseTwo.Manuscript.PeterWeyl
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    (q : d.SectionData)

omit [CharP K 2] [Algebra.FiniteType K A] in
include q in
theorem stage_in_level (m : ℤ) :
    (stage d m).image ≤ d.W G.tateAction.rep (2*m) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := ((stage d m).mem_image x).mp hx
  have hb : a.val ∈ q.big.diagonal_split.level (2*m) := by
    intro g
    rw [G.diagonal_biaction]
    exact q.big.add.restrict_bound G.diagonal_biaction q.big.decomposition (ha (g,g))
  let f := (Inversion.fixedIncl G.σ).toLinearMap
  have he (g : G.Point K) (b : Frontier.Tate.fixedRing G.σ.toRingHom) :
      f (G.fixedAction.rep.onPoints g b) = G.diagonal g (f b) := by
    rw [AlgebraAction.act_rep, G.diagonal_apply, ← G.conjugation_act]
    exact (AlgebraAction.Equivariant.on_act G.fixed_action_equivariant g b).symm
  have hv : a ∈ d.W G.fixedAction.rep (2*m) := by
    intro g i hi
    apply Subtype.ext
    change f _ = 0
    rw [(d.split G.fixedAction.rep).natural q.big.diagonal_split f (fun t _ => he t), he]
    exact hb g i hi
  apply (d.split G.fixedAction.rep).level_map (d.split G.tateAction.rep)
    (clsAlg K G.σ.toRingHom).toLinearMap _ hv
  intro g b
  rw [AlgebraAction.act_rep, AlgebraAction.act_rep]
  exact (AlgebraAction.Equivariant.on_act G.tate_action_equivariant g b).symm

theorem stage_count (hl : d.OrdinaryLower) (m : ℕ) :
    Function.Injective (stage d m).stageMap ∧
    Module.Finite K (stage d m).image ∧
    Module.finrank K (stage d m).image = q.expansion.size m := by
  let D := q.parameters.ordinary q.positive q.representative q.dense q.opposes q.expansion
    q.sections ((q.parameters.dimensionBound_iff q.positive q.representative q.dense
      q.opposes q.expansion).mpr hl)
  have hn : q.cell.Open q.cell.n :=
    ⟨1, q.cell.unit.upper, 1, q.cell.unit.torus, 1, q.cell.unit.upper, by simp⟩
  have perfect (x : K) : ∃ y : K, y^2 = x :=
    IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  have hd : (q.cell.stages (m+1)).Detect (orbitValue q.cell.n).toLinearMap := by
    let b := D.twoSided
    let := b.finite
    exact (Tower.Realized.count (D.at_open hn) perfect G.involutive b.raises
      (orbitValue_kill q.cell.inv) (orbitValue_zero q.cell.n) G.diagonal_inv (m+1)).1
  refine ⟨(stage d m).stageMap_injective (orbitValue q.cell.n).toLinearMap
    (orbitValue_kill q.cell.inv) (stage_detect q m hd), ?_⟩
  rw [stage_image q]
  obtain ⟨hfin,hsize⟩ := D.size perfect hn q.cell.inv (m+1)
  refine ⟨hfin, hsize.trans ?_⟩
  have h : ((m+1 : ℕ) : ℤ)-1 = m := by omega
  exact (q.expansion.size_eq (m+1)).symm.trans (congrArg q.expansion.size h)

/-- The Tate classes of P_m, taken before passing to the ambient Tate
ring, give precisely W_m after the inverse scalar twist. -/
theorem proposition3_5_height (d : F.Data) (red : G.Reductive) (m : ℕ) :
    Function.Injective (stage d m).stageMap ∧
    Untwist.sub (stage d m).image = d.W (G.tateUntwist red.smooth).rep m ∧
    Module.Finite K (stage d m).image ∧
    Module.finrank K (stage d m).image =
      ∑ i ∈ (d.index_geometry red).2.upto m, Module.finrank K (d.nabla i.val) := by
  let q := d.orderSectionData red
  obtain ⟨rank, hr⟩ := root_structure K G red F d
  obtain ⟨hi,hf,hd⟩ := stage_count q (rank.ordinary_lower red hr) m
  refine ⟨hi, ?_, hf, hd⟩
  have hle : Untwist.sub (stage d m).image ≤ d.W (G.tateUntwist red.smooth).rep m := by
    change _ ≤ d.W (G.tateAction.untwist red.smooth (G.tate_factors red.smooth)).rep m
    rw [d.untwist_height]
    exact fun _ hx => stage_in_level q _ hx
  obtain ⟨hfin,he⟩ := (d.tateRows red).height_size q.expansion
    (fun i => q.finite i.val) m
  let := hfin
  let := isNoetherian_of_isNoetherianRing_of_finite K ↥(d.W (G.tateUntwist red.smooth).rep m)
  let := Module.Finite.of_injective (Submodule.inclusion hle)
      (Submodule.inclusion_injective hle)
  exact Submodule.eq_of_le_of_finrank_eq hle ((Untwist.finrank _).trans (hd.trans he.symm))

end
end PhaseTwo.Manuscript.PeterWeyl
