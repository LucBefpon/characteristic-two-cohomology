import PhaseTwo.ManuscriptEarlyLocalGaugeChart
import PhaseTwo.RepJetInverse

/-! # The global polynomial pullback is étale at the marked point -/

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

variable [IsAlgClosed K] (s : Data hy P)

include b s in
theorem full (red : G.Reductive) :
    ∃ m : Scaled G.polyD (T), (o) m.u = 1 ∧ (o).comp m.f = G.model.atVector y ∧
      JetAt m.f (o) := by
  obtain ⟨f,hf,hc,hd⟩ := chart b s red
  obtain ⟨m,hu,hp,hm⟩ :=
    clear_denominator (o) (D := G.polyD) (E := (T)) G.model.quadratic f hc
  refine ⟨m,hu,hp.trans hf,jet_inverse (polynomial_infSmooth _ _) ?_⟩
  let φ := OrbitRank.differential m.f (o)
  have he (a : tangentSpace (o)) : coordDir G.lieBasis (φ a) = linear s (coords b P a) := by
    apply G.lieBasis.equivFun.injective
    funext i
    change G.lieBasis.coord i (coordDir G.lieBasis (φ a)) = G.lieBasis.repr _ i
    rw [coordDir_coord,← G.coordLift_apply,← hd]
    change a.val (m.f (X i)) = (tangent (o) a).val (f (G.linearJet (G.coordLift i)))
    rw [G.linearJet_coordLift,hm]
  have hb := (linear_bijective s).comp (coords_bijective b P)
  have ht := coordDir_bijective G.lieBasis ((o).comp m.f)
  constructor
  · intro a c h
    apply hb.1
    exact (he a).symm.trans ((congrArg (coordDir G.lieBasis) h).trans (he c))
  intro t
  obtain ⟨a,ha⟩ := hb.2 (coordDir G.lieBasis t)
  exact ⟨a,ht.1 ((he a).trans ha)⟩

end Slice

end
end PhaseTwo.Manuscript.Local
