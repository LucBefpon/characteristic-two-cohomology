import CharTwo.MiddleOrdinary
import CharTwo.VertexSchemeFlags

/-!
# Central weight projections for Proposition 3.3

The finite ordinary rows in the comparison proof use a height corrected
by a central term. Cutting a lift to a prescribed central weight preserves
its coefficient and all the translation tests on that weight. This permits
removing the central term without requiring the printed rows to be finite.
-/

namespace PhaseTwo.Manuscript.PeterWeyl
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.Symbol
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)

def central (d : F.Data) (i : F.P) : F.P := fun k => Lattice.pair i (d.central k)

include q in
theorem opposite_central (i : F.P) : central d (-d.w₀ i) = -central d i := by
  funext k
  change Lattice.pair (-d.w₀ i) (d.central k) = -Lattice.pair i (d.central k)
  rw [neg_pair, q.expansion.central]

include q in
theorem opposite_height (i : F.P) : d.height (-d.w₀ i) = d.height i := by
  have hn : d.height (-d.w₀ i) = -d.height (d.w₀ i) := neg_pair _ _
  rw [hn, q.opposes.reverses q.representative, neg_neg]

theorem actual_central {i : F.P × F.P} {a : A}
    (ha : a ∈ q.big.weights.eig G.biaction i) (hn : a ≠ 0) :
    central d i.2 = -central d i.1 := by
  funext k
  change Lattice.pair i.2 (d.central k) = -Lattice.pair i.1 (d.central k)
  apply eq_neg_of_add_eq_zero_right
  apply powers_separate (K := K)
  intro z
  let t := F.T.τ (cocharacter (d.central k) z)
  have ht : t ∈ F.T.τ.range := ⟨_, rfl⟩
  have he : G.biaction (t,t) a = a := by
    apply q.big.regular_injective
    funext x
    have htx : t * x = x * t := q.parameters.central q.big x k z
    rw [G.biaction_regular, mul_assoc, ← htx, inv_mul_cancel_left]
  have hw := (q.big.weights.mem_eig _).mp ha (t,t) ⟨ht,ht⟩
  change G.biaction (t,t) a = (F.T.χ i.1 t * F.T.χ i.2 t) • a at hw
  have h₁ : F.T.χ i.1 t * F.T.χ i.2 t = 1 :=
    smul_left_injective K hn (hw.symm.trans (he.trans (one_smul _ _).symm))
  dsimp only [t] at h₁
  rw [F.T.χ_apply, F.T.χ_apply, character_pair, character_pair] at h₁
  rw [zpow_add]
  exact Units.ext h₁

theorem translated_central {i j : F.P × F.P} {a : A} (g : G.Point K × G.Point K)
    (ha : a ∈ q.big.weights.eig G.biaction i)
    (hn : q.big.decomposition.proj j (G.biaction g a) ≠ 0) :
    central d i.1 = central d j.1 := by
  funext k
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  let t := F.T.τ (cocharacter (d.central k) z)
  have ht : (t, 1) ∈ q.big.weights.torus := ⟨⟨_, rfl⟩, q.big.unit.torus⟩
  have htg : (t,1) * g = g * (t,1) := by
    apply Prod.ext
    · exact q.parameters.central q.big g.1 k z
    simp
  have hw := q.big.decomposition.torus_proj ht j (G.biaction g a)
  have ha' : G.biaction (t,1) (G.biaction g a) = G.biaction g (G.biaction (t,1) a) := by
    rw [← mul_apply_eq_comp, ← map_mul, htg, map_mul, mul_apply_eq_comp]
  rw [ha', (q.big.weights.mem_eig _).mp ha _ ht, map_smul, map_smul] at hw
  have h₁ := smul_left_injective K hn hw
  change d.weights.χ i.1 t * d.weights.χ i.2 1 =
    d.weights.χ j.1 t * d.weights.χ j.2 1 at h₁
  rw [q.big.unit.χ, q.big.unit.χ, mul_one, mul_one] at h₁
  change F.T.χ i.1 (F.T.τ _) = F.T.χ j.1 (F.T.τ _) at h₁
  rw [F.T.χ_apply, F.T.χ_apply, character_pair, character_pair] at h₁
  rw [zpow_sub, mul_inv_eq_one]
  exact Units.ext h₁

open Classical in
def select (P : F.P → Prop) (a : A) : A :=
  ∑ i ∈ q.big.decomposition.support a,
    if P (central d i.1) then q.big.decomposition.proj i a else 0

open Classical in
theorem select_proj (P : F.P → Prop) (a : A) (g : G.Point K × G.Point K)
    (j : F.P × F.P) :
    q.big.decomposition.proj j (G.biaction g (select q P a)) =
    if P (central d j.1) then q.big.decomposition.proj j (G.biaction g a) else 0 := by
  classical
  unfold select
  conv_rhs => rw [← q.big.decomposition.sum_proj a]
  rw [map_sum, map_sum, map_sum, map_sum]
  have h₀ : (0 : A) = ∑ _i ∈ q.big.decomposition.support a, (0 : A) := by simp
  conv_rhs => rw [h₀, ← Finset.sum_ite_irrel]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [apply_ite (G.biaction g), map_zero, apply_ite (q.big.decomposition.proj j), map_zero]
  by_cases h : q.big.decomposition.proj j (G.biaction g (q.big.decomposition.proj i a)) = 0
  · simp [h]
  rw [translated_central q g (q.big.decomposition.weight_proj i a) h]

theorem central_sum {i : F.P × F.P} {a : A}
    (ha : a ∈ q.big.weights.eig G.biaction i) (hn : a ≠ 0) :
    d.centralSize i.2 = d.centralSize i.1 := by
  apply Finset.sum_congr rfl
  intro k _
  have he := congrFun (actual_central q ha hn) k
  change Lattice.pair i.2 (d.central k) = -Lattice.pair i.1 (d.central k) at he
  rw [he, abs_neg]

/-- The two splittings on regular functions have literally the same projections. -/
theorem same_projection (i : F.P × F.P) :
    q.cell.decomposition.proj i = q.big.decomposition.proj i := rfl

theorem select_height (m : ℕ) (i : F.P) (hi : d.height i = m) (a : A)
    (ha : a ∈ q.cell.decomposition.level (2 * d.properHeight i)) :
    select q (· = central d i) a ∈ q.big.decomposition.level (2 * (m : ℤ)) := by
  intro g j hj
  rw [select_proj]
  split
  · next he =>
      by_contra hn
      have hs := central_sum q (q.big.decomposition.weight_proj j (G.biaction g a)) hn
      have h₁ : d.centralSize j.1 = d.centralSize i := by
        apply Finset.sum_congr rfl
        intro k _
        exact congrArg (fun n : ℤ => |n|) (congrFun he k)
      apply hn
      rw [← same_projection]
      apply ha
      change 2 * (m : ℤ) < d.height j.1 + d.height j.2 at hj
      change 2 * d.properHeight i < d.properHeight j.1 + d.properHeight j.2
      unfold Flag.Data.properHeight
      omega
  · rfl

end
end PhaseTwo.Manuscript.PeterWeyl
