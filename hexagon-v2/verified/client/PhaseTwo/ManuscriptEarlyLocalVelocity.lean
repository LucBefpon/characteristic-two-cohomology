import PhaseTwo.ManuscriptEarlyLocalPath
import CharTwo.Main
import CharTwo.SymbolCascadeDensity

/-! # Lifting a prescribed tangent direction to a regular group element -/

namespace PhaseTwo.Manuscript.Local
noncomputable section
open CharTwo CharTwo.Local PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B : Type} [Field K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]

namespace Path
open CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank
variable {G : AffineGroup K A} {q : B →ₐ[K] K}
  (hq : ∀ x, q x ≠ 0 → IsUnit x)

variable [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K]

theorem velocity (red : G.Reductive) (x : G.lie) :
    ∃ f : K → G.Point K, HasVelocity f x := by
  let : IsDomain A := red.domain
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  obtain ⟨f,hf,_⟩ := (rank.spaces hr).directions_all (F.T.self_of_maximal red F.maximal) x
  exact ⟨f,hf⟩

include hq in
theorem direction (red : G.Reductive) (x : G.lie) {w : B} (hw : q w = 0) :
    ∃ g : G.Point B, q.toLinearMap.comp g.eval.toLinearMap = (1 : G.Point K).eval.toLinearMap ∧
      ∀ v : tangentSpace q, v.val.comp g.eval.toLinearMap = v.val w • x.val.lin := by
  obtain ⟨f,hf⟩ := velocity red x
  choose g hg hp hv using fun a => realize hq hw (hf a)
  have hc : ∀ c : K, g (algebraMap K A c) = algebraMap K B c := by
    intro c
    apply Value.unique hq hw _ (Value.constant w c)
    simpa only [AlgHom.commutes,Algebra.algebraMap_self_apply] using hg (algebraMap K A c)
  let p : G.Point B := ⟨{
    toFun := g
    map_zero' := by simpa only [map_zero] using hc 0
    map_one' := by simpa only [map_one] using hc 1
    map_add' := by
      intro a b
      apply Value.unique hq hw _ ((hg a).add (hg b))
      simpa only [map_add] using hg (a+b)
    map_mul' := by
      intro a b
      apply Value.unique hq hw _ ((hg a).mul (hg b))
      simpa only [map_mul] using hg (a*b)
    commutes' := hc }⟩
  refine ⟨p,?_,fun v => ?_⟩
  · ext a
    rw [LinearMap.comp_apply,AlgHom.toLinearMap_apply,AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply,Point.one_eval,Algebra.algebraMap_self_apply]
    exact hp a
  · ext a
    exact hv a v

end Path

end
end PhaseTwo.Manuscript.Local
