import CharTwo.HaarSpec

/-!
# Middle torus coefficients and the two-sided matrix

In a monomial component of the regular representation, testing at
the longest representative forces the second label to be the
contragredient of the first. This relates multiplicative coefficients
on the cell to the linear rows used for both filtrations.
-/
namespace CharTwo.AffineGroup.Flag.Data.SectionData
open Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} (q : d.SectionData)
  {a b c : F.P} {x y : A} {u v : G.Point K}


abbrev cell := q.parameters.cell q.positive q.representative q.dense

abbrev labels := q.expansion.labels q.representative q.opposes q.cell

theorem covers : q.cell.Covers q.labels :=
  q.parameters.covers q.positive q.representative q.dense q.opposes q.expansion

theorem match_iff (i : F.P × F.P) : q.cell.Matched i ↔ i.2 = -d.w₀ i.1 :=
  q.representative.matched (q.parameters.contracts q.positive) q.dense i

theorem match_of_nonzero {i : F.P × F.P}
    (hx : x ∈ q.cell.weights.eig G.biaction i) (hn : q.cell.test x ≠ 0) : i.2 = -d.w₀ i.1 := by
  apply (q.match_iff _).mp
  obtain ⟨hl,hr⟩ := (G.commutesLR.eig_iff q.cell.unit).mp hx
  intro t ht
  have he : G.regular (G.regularR t x) q.cell.n =
      G.regular (G.regularL (q.cell.n*t⁻¹*q.cell.n) x) q.cell.n := by
    rw [G.regular_right,G.regular_left,mul_inv_rev,mul_inv_rev,inv_inv,q.cell.inv,
      mul_assoc,mul_assoc,q.cell.square_one,mul_one]
  rw [(d.boundedWeights.mem_eig _).mp hr t ht,
      (d.boundedWeights.mem_eig _).mp hl _ (q.cell.torus t ht),map_smul,map_smul] at he
  exact mul_right_cancel₀ hn he

theorem test_proj (a : F.P) (x : A) :
    q.cell.test (q.cell.decomposition.proj (a,-d.w₀ a) x) =
      q.cell.test (d.regular_split.proj a x) := by
  have he : d.regular_split.proj a x = q.cell.split.proj a x := rfl
  rw [he,← q.cell.decomposition.sum_proj x,map_sum,map_sum,map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let z := q.cell.decomposition.proj i x
  have hz : z ∈ q.cell.weights.eig G.biaction i := q.cell.decomposition.weight_proj _ _
  have hl := ((G.commutesLR.eig_iff q.cell.unit).mp hz).1
  by_cases ha : a = i.1
  · subst a
    rw [q.cell.split.proj_same hl]
    by_cases hj : i.2 = -d.w₀ i.1
    · rw [← hj,Prod.mk.eta,q.cell.decomposition.proj_same hz]
    rw [q.cell.decomposition.proj_other (fun e => hj (congrArg Prod.snd e.symm)) hz,map_zero]
    exact (by_contra fun hn => hj (q.match_of_nonzero hz hn)).symm
  rw [q.cell.split.proj_other ha hl,q.cell.decomposition.proj_other
    (fun e => ha (congrArg Prod.fst e)) hz]

theorem middle_matrix (a : F.P) (x : A) (u v : G.Point K) :
    q.middle a x u v =
      q.cell.decomposition.matrix q.cell.test (a,-d.w₀ a) x (u⁻¹,v⁻¹) := by
  rw [Weights.Split.matrix_apply,show (u⁻¹,v⁻¹)⁻¹ = (u,v) by simp,q.test_proj,G.biaction_apply,
    G.commutesLR,← G.commutesLR.rev.proj_other d.regular_split]
  exact (G.regular_right _ _ _).symm

theorem middle_zero (a : F.P) (u v : G.Point K) : q.middle a 0 u v = 0 := by
  simp [middle]

theorem middle_add (a : F.P) (x y : A) (u v : G.Point K) :
    q.middle a (x+y) u v = q.middle a x u v + q.middle a y u v := by
  simp [middle]

theorem middle_smul (a : F.P) (r : K) (x : A) (u v : G.Point K) :
    q.middle a (r • x) u v = r * q.middle a x u v := by
  simp [middle]

theorem middle_left (a : F.P) (x : A) (g u v : G.Point K) :
    q.middle a (G.regularL g x) u v = q.middle a x (u*g) v := by
  rw [middle,middle,map_mul,mul_apply_eq_comp]

theorem middle_right (a : F.P) (x : A) (g u v : G.Point K) :
    q.middle a (G.regularR g x) u v = q.middle a x u (v*g) := by
  rw [middle,middle,G.commutesLR,← G.commutesLR.rev.proj_other d.regular_split,G.regular_right,mul_assoc]

theorem middle_inv (a : F.P) (x : A) (u v : G.Point K) :
    q.middle a (G.σ x) u v = q.middle (-d.w₀ a) x v u := by
  rw [middle_matrix,middle_matrix,q.cell.matrix_inv,map_neg,q.representative.involution,neg_neg]
  rfl

theorem middle_translate (a : F.P) (x : A) (u v : G.Point K) (t : TorusPoints K F.rank) :
    q.middle a x (F.T.τ t*u) v = (character a t : K) * q.middle a x u v := by
  rw [middle,middle,map_mul,mul_apply_eq_comp,d.regular_split.torus_proj (t := F.T.τ t)
    (show F.T.τ t ∈ d.weights.torus from ⟨t,rfl⟩),map_smul,Pi.smul_apply,smul_eq_mul]
  exact congrArg (· * _) (F.T.χ_apply a t)

theorem middle_sum (x : A) (u v : G.Point K) (t : TorusPoints K F.rank) :
    ∑ a ∈ d.regular_split.support (G.regularL u x), (character a t : K) * q.middle a x u v =
      G.regular x (u⁻¹*(F.T.τ t)⁻¹*q.representative.n*v) := by
  simp only [← q.middle_translate]
  simp only [middle,map_mul,mul_apply_eq_comp]
  have he (a : F.P) : d.regular_split.proj a (G.regularL (F.T.τ t) (G.regularL u x)) =
      G.regularL (F.T.τ t) (d.regular_split.proj a (G.regularL u x)) := by
    rw [d.regular_split.torus_proj (t := F.T.τ t) (show F.T.τ t ∈ d.weights.torus from ⟨t,rfl⟩),
      (d.weights.mem_eig _).mp (d.regular_split.weight_proj a _) _ ⟨t,rfl⟩]
  simp only [he,← Finset.sum_apply,← map_sum,d.regular_split.sum_proj,G.regular_left,mul_assoc]

end
end CharTwo.AffineGroup.Flag.Data.SectionData
