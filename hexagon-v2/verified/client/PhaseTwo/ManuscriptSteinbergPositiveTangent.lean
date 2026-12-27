import PhaseTwo.ManuscriptSteinbergFixedPoint
import CharTwo.SymbolBorelDensity
import CharTwo.LocalTorusNormal

/-! # Positive Borel tangents lie in the positive half -/

namespace PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.OrbitRank CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {K A B R M ι : Type} [Field K] [CommRing A] [Algebra K A]
  [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
  [AddCommGroup M] [Module K M] {G : AffineGroup K A} {r p : ℕ}

open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.Manuscript.Forms PhaseTwo.Manuscript.ClassFunctions
variable {F : G.Flag} {d : F.Data}

open CharTwo.Symbol CharTwo.Projective
namespace Flags
variable {T : G.Torus r} {η : Lattice r} {π : CharTwo.Symbol.Action K (G.Point K) M}
  {D : Set M} {H J : Subgroup (G.Point K)}

theorem contracted {a : F.P} (q : F.Parameter a) {ξ : F.Y}
    (ha : 0 < Lattice.pair a ξ) (z : K) : q.u z ∈ F.T.rising ξ := by
  intro b
  obtain ⟨p,hp,h⟩ := q.contracted ξ ha z b
  exact ⟨p,hp,fun t => by rw [F.T.flow_eq,h]⟩

variable [Infinite K]

theorem parameter_lie {a : F.P} (q : F.Parameter a) (hq : ∀ z, q.u z ∈ H) :
    Parameter.vector q ∈ subgroupLie H := by
  intro b hb
  have he : q.path.eval b = 0 := by
    apply poly_units_ext
    intro z
    rw [Polynomial.eval_zero,← Point.specializeAt_eval,q.path_at,hb _ (hq _)]
  rw [PhaseTwo.Manuscript.Forms.Parameter.vector_apply,he,Polynomial.coeff_zero]

variable [Algebra.FiniteType K A]

theorem expansion (ht : T.τ.range ≤ H) {x : G.lie} (hx : x ∈ subgroupLie H) :
    ∃ (S : Finset (Lattice r)) (v : Lattice r → G.lie),
      (∀ i ∈ S, T.Weight i (v i) ∧ v i ≠ 0 ∧ v i ∈ subgroupLie H) ∧ ∑ i ∈ S, v i = x := by
  obtain ⟨S,v,hw,he⟩ := ad_expansion T x
  refine ⟨S,v,fun i hi => ⟨(hw i hi).1,(hw i hi).2,?_⟩,he⟩
  intro a ha
  apply coefficient_zero (K := K) S (fun j => G.jetCovector a (v j)) _ i hi
  intro t
  rw [show ∑ j ∈ S, (character j t : K) • G.jetCovector a (v j) =
    G.jetCovector a (localAd (T.τ t) x) by
      rw [← he,map_sum,map_sum]
      exact Finset.sum_congr rfl fun j hj => by rw [(hw j hj).1 t,map_smul]]
  exact subgroupLie_ad hx (ht ⟨t,rfl⟩) a ha

theorem positive_lie (g : Geometry d) : subgroupLie F.plus ≤ subgroupLie (F.T.half d.twiceRho) := by
  intro x hx
  have ht : F.T.τ.range ≤ F.plus := by rw [← F.opposite]; exact inf_le_left
  obtain ⟨S,v,hw,rfl⟩ := expansion ht hx
  refine Submodule.sum_mem _ fun i hi => ?_
  obtain ⟨hw,hn,hv⟩ := hw i hi
  by_cases h0 : i = 0
  · subst i
    exact Hull.lie_le (F.T.torus_half _) (g.central _ hw)
  have ha := (d.positive i).mpr ⟨h0,_,hv,hn,hw⟩
  obtain ⟨q,hq⟩ := g.lift (g.positive ha) hw
  rw [← hq]
  exact Hull.lie_le (F.T.rising_half _) (parameter_lie q (contracted q (g.support.positive i ha)))


end Flags

end
end PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
