import PhaseTwo.ManuscriptEarlyPWExact
import CharTwo.HeightSquares

/-!
# The two filtrations give the same Tate subspaces in Proposition 3.5

Inversion negates the central character. On an invariant representative
we remove one side of each nonzero pair by a transfer in the printed
stage. What remains belongs to the finite auxiliary stage. This also
descends detection of transfers to the printed stage.
-/

namespace PhaseTwo.Manuscript.PeterWeyl
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)

/-- The printed two-sided stage, with the involution restricted to it. -/
def stage (d : F.Data) (m : ℤ) : Stage G.σ.toLinearMap where
  space := P d m
  invariant _ hx := bi_inv d.regular_split d.unitLaws hx

theorem proper_in_stage (m : ℕ) : (q.cell.stages (m+1)).space ≤ P d m := by
  intro x hx g i hi
  change x ∈ q.cell.decomposition.level (heightCut (m+1)) at hx
  change 2 * (m : ℤ) < d.height i.1 + d.height i.2 at hi
  rw [← same_projection q]
  apply hx
  rw [heightCut_succ]
  exact hi.trans_le (add_le_add (d.height_le_proper i.1) (d.height_le_proper i.2))

theorem select_mem (p : F.P → Prop) {m : ℤ} {x : A} (hx : x ∈ P d m) :
    select q p x ∈ P d m := by
  intro g i hi
  rw [select_proj q]
  split
  · exact hx g i hi
  · rfl

private theorem swap_proj (g : G.Point K × G.Point K) (i : F.P × F.P) (x : A) :
    q.big.decomposition.proj i (G.biaction g (G.σ x)) =
      G.σ (q.big.decomposition.proj i.swap (G.biaction g.swap x)) := by
  rw [bi_proj_inv q.big.split q.big.unit, Prod.swap_swap, G.biaction_inv, Prod.swap_swap]

private theorem central_ne {g : G.Point K × G.Point K} {i : F.P × F.P} {m : ℕ} {x : A}
    (hx : x ∈ P d m) (hi : heightCut (m+1) < q.cell.weights.ht i)
    (hn : q.big.decomposition.proj i (G.biaction g x) ≠ 0) :
    central d i.1 ≠ 0 := by
  intro he
  have hz : d.centralSize i.1 = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    have hk : Lattice.pair i.1 (d.central k) = 0 := congrFun he k
    rw [hk, abs_zero]
  have h := central_sum q (q.big.decomposition.weight_proj i (G.biaction g x)) hn
  change heightCut (m+1) < d.properHeight i.1 + d.properHeight i.2 at hi
  rw [heightCut_succ, Flag.Data.properHeight, Flag.Data.properHeight, h, hz,
    add_zero, add_zero] at hi
  exact hn (hx g i hi)

private def chosen (v : F.P) : Prop := Encodable.encode v < Encodable.encode (-v)

omit [IsAlgClosed K] in
private theorem chosen_neg {v : F.P} (hv : v ≠ 0) : chosen (-v) ↔ ¬ chosen v := by
  have h : Encodable.encode (-v) ≠ Encodable.encode v := by
    intro he
    apply hv
    funext k
    have hk : -v k = v k := congrFun (Encodable.encode_injective he) k
    change v k = 0
    omega
  rw [chosen, chosen, neg_neg, not_lt]
  exact lt_iff_le_and_ne.trans (and_iff_left h)

/-- Removing a transfer from the same printed stage leaves central weight
zero, where the two height functions agree. -/
theorem remove_pairs {m : ℕ} {x : A} (hx : x ∈ P d m) (hs : G.σ x = x) :
    ∃ z ∈ P d m, x - (z + G.σ z) ∈ (q.cell.stages (m+1)).space := by
  refine ⟨select q chosen x, select_mem q chosen hx, ?_⟩
  intro g i hi
  rw [same_projection q, map_sub, map_add, map_sub, map_add, swap_proj, select_proj,
    select_proj, apply_ite G.σ, map_zero, ← swap_proj, hs, sub_eq_zero]
  by_cases hn : q.big.decomposition.proj i (G.biaction g x) = 0
  · simp [hn]
  have hc := actual_central q (q.big.decomposition.weight_proj i (G.biaction g x)) hn
  have h' : chosen (central d i.swap.1) ↔ ¬ chosen (central d i.1) := by
    change chosen (central d i.2) ↔ _
    rw [hc, chosen_neg (central_ne q hx hi hn)]
  by_cases h : chosen (central d i.1)
  · rw [ite_eq_left h, ite_eq_right (fun hc => h'.mp hc h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (h'.mpr h), zero_add]

theorem stage_image (m : ℕ) :
    (stage d m).image = (q.cell.stages (m+1)).image := by
  refine le_antisymm ?_ (Stage.image_mono _ _ (proper_in_stage q m))
  intro u hu
  obtain ⟨x,hx,rfl⟩ := ((stage d m).mem_image u).mp hu
  obtain ⟨z,_,hz⟩ := remove_pairs q (m := m) hx x.property
  have hfix : G.σ (z + G.σ z) = z + G.σ z := by
    rw [map_add, G.involutive, add_comm]
  let b : Frontier.Tate.fixedRing G.σ.toRingHom := ⟨z + G.σ z, hfix⟩
  refine ((q.cell.stages (m+1)).mem_image _).mpr ⟨x-b,hz,?_⟩
  have hb : Symbol.cls G.σ.toRingHom b = 0 := (cls_eq_zero_iff b).mpr ⟨z,rfl⟩
  change clsAlg K G.σ.toRingHom (x-b) = _
  rw [map_sub, show clsAlg K G.σ.toRingHom b = 0 from hb, sub_zero]
  rfl

variable [CharP K 2]

theorem stage_detect (m : ℕ)
    (h : (q.cell.stages (m+1)).Detect (orbitValue q.cell.n).toLinearMap) :
    (stage d m).Detect (orbitValue q.cell.n).toLinearMap := by
  intro x hx hs he
  obtain ⟨z,hz,h'⟩ := remove_pairs q (m := m) hx hs
  have hf : G.σ (x - (z + G.σ z)) = x - (z + G.σ z) := by
    rw [map_sub, map_add, G.involutive, show G.σ x = x from hs, add_comm (G.σ z)]
  have h₀ : orbitValue q.cell.n (x - (z + G.σ z)) = 0 := by
    rw [map_sub, orbitValue_kill q.cell.inv, sub_zero]
    exact he
  obtain ⟨b,hb,hb'⟩ := ((q.cell.stages (m+1)).mem_norms _).mp (h _ h' hf h₀)
  refine ((stage d m).mem_norms _).mpr ⟨b+z,(P d m).add_mem (proper_in_stage q m hb) hz,?_⟩
  change b + z + G.σ (b + z) = x
  change b + G.σ b = x - (z + G.σ z) at hb'
  rw [map_add, add_add_add_comm, hb', sub_add_cancel]

end
end PhaseTwo.Manuscript.PeterWeyl
