import PhaseTwo.ManuscriptEarlyLocalExtend
import PhaseTwo.ManuscriptEarlyLocalFamily

/-! # Independent tangent directions in the group-valued part of the chart -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Slice
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
open PhaseTwo.Rep Germ Stabilization CharTwo.Local.Pairs MvPolynomial

variable {W J : Type} [AddCommGroup W] [Module K W] [Fintype J]
  [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A} {y : G.lie}
  {hy : G.rsq y = 0} {P : Law K W J}

variable {n : ℕ} (b : Module.Basis (Fin n) K (orbitImage y))
local notation "Nι" => Fin n
local notation "o" => O K (Slots Nι J)
local notation "Rloc" => RingAt (o)
local notation "q" => Germ.eval (o)
local notation "T" => total Nι P.D
local notation "δ" => Germ.differential (o) (T)
local notation "ρ" => rename (z (I := Nι) (J := J)) (R := K)

variable [IsAlgClosed K]

theorem motion (red : G.Reductive) (hy : G.rsq y = 0) :
    ∃ g : G.Point (Rloc),
    (q).toLinearMap.comp g.eval.toLinearMap = (1 : G.Point K).eval.toLinearMap ∧
    ∀ a : tangentSpace (o),
      (tangent (o) a).val.comp g.eval.toLinearMap = (adSection hy (coords b P a).1).val.lin ∧
      (Gauge.tangentD (δ) (q) (residue_d P n) (tangent (o) a)).val.comp g.eval.toLinearMap =
        (adSection hy (coords b P a).2.2).val.lin := by
  let w : Fin n → (Rloc) := fun i => η (o) (X (u i))
  have hw (i : Fin n) : (q) (w i) = 0 := (eval_η _ _).trans (O_X _)
  obtain ⟨g,hg,hv⟩ := Path.family (fun _ => Germ.unit (o)) red
    (fun i => adSection hy (b i)) w hw Finset.univ
  refine ⟨g,hg,fun a => ⟨?_,?_⟩⟩
  · rw [hv,coords_first,map_sum]
    simp only [w,tangent_base,map_smul]
  · have he (i : Fin n) : (Gauge.tangentD (δ) (q) (residue_d P n)
        (tangent (o) a)).val (w i) = a.val (X (v i)) := by
      change (tangent (o) a).val ((δ).d (η (o) (X (u i)))) = _
      rw [differential_base,tangent_base]
      exact congrArg a.val (du P.D i)
    rw [hv,coords_third,map_sum]
    simp only [he,map_smul]

end Slice

end
end PhaseTwo.Manuscript.Local
