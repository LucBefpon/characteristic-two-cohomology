import PhaseTwo.KernelFieldFiber
import PhaseTwo.SquarePairDomains

/-! # Density of the orbit morphism and the geometric pointwise orbit -/
namespace PhaseTwo.KernelField
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 760000

open HeightConjugate LineField CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A}
    (red : G.Reductive) {x : Null G} {y : Invol G} (hp : Pair red x y)
open CharTwo.AffineGroup.AlgebraAction

theorem dense_of_points (hd : DenseConeOrbit red x) : Dense red x := by
  let := (SquarePair.domains red).1
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  by_contra hn
  obtain ⟨g,hg⟩ := hd.hits hn
  apply hg
  rw [coneEval_translate red.smooth x.val x.property g _ rfl,AlgHom.comp_apply,
    ← orbitAt_eval]
  change g.eval ((G.coneAction red.smooth).orbitAt (atNull x) a) = 0
  rw [ha,map_zero]

theorem dense_closed [IsAlgClosed K] (x : Null G) :
    Dense red x ↔ DenseConeOrbit red x := by
  refine ⟨fun hd => ?_,dense_of_points red⟩
  let O := Set.range fun g : G.Point K =>
    (⟨RingHom.ker (g.eval.comp ((G.coneAction red.smooth).orbitAt (atNull x))),
      RingHom.ker_isPrime _⟩ : PrimeSpectrum G.Cone)
  have he : PrimeSpectrum.vanishingIdeal O = ⊥ := by
    apply bot_unique
    intro a ha
    apply Ideal.mem_bot.mpr
    apply hd
    rw [map_zero]
    apply G.separating_of_smooth red.smooth
    intro g
    rw [map_zero]
    exact (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha _ (Set.mem_range_self g)
  change _root_.Dense O
  rw [dense_iff_closure_eq,← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,he,
    PrimeSpectrum.zeroLocus_bot]

theorem dense_geometric (L : Type) [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    (x : Null G) :
    Dense red x ↔ DenseConeOrbit (red.extendField L) (extendNull red L x) :=
  (dense_extend L red x).symm.trans (dense_closed _ _)

theorem exists_dense [IsAlgClosed K] :
    ∃ (x : Null G) (y : Invol G), Pair red x y ∧ Dense red x := by
  obtain ⟨F⟩ := flag_existence K G red
  obtain ⟨d⟩ := F.data_exists red
  obtain ⟨rc⟩ := d.cascadeParameters_exist red
  obtain ⟨_,hx,_,o⟩ := (d.orbits red).manuscript rc
  let x : Null G := ⟨rc.X,hx⟩
  exact ⟨x,expPoint red x,SquarePair.exponential red x,dense_of_points red (dense_of_row o.lie)⟩

end
end PhaseTwo.KernelField
