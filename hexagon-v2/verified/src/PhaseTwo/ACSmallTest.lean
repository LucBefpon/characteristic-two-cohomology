import PhaseTwo.ACHexColumn
import PhaseTwo.ACSpinData

/-! # The threefold obstruction for G₂, B₃ and D₄ -/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

open CharTwo.Extension.FaceData CharTwo.Extension.WeylInvolutions
open CharTwo.ExtensionA204.IntegrationDischarge


variable {s m : Node d} {p : d.RootGroups} {f : Vec A}

theorem HexFamily.orbit (h : HexFamily p s m f) (red : G.Reductive)
    (fr : Hexagon d s m) (w : A) : ColumnOrbit G (fill f w) := by
  intro ℓ hℓ g
  have hall (n : Fin 8) : ℓ (f n) = 0 := by
    fin_cases n
    · exact hℓ 0
    · exact hℓ 1
    · exact hℓ 2
    · exact (congrArg ℓ h.z3).trans (map_zero _)
    · exact (congrArg ℓ h.z4).trans (map_zero _)
    · exact hℓ 5
    · exact hℓ 6
    exact hℓ 7
  suffices ∀ n, (ℓ.comp (G.regularL g⁻¹)) (f n) = 0 from this 7
  refine orbit_induction red p (fun y => ∀ n, y (f n) = 0) ?_ ?_ hall g
  · intro t y hy n
    rw [LinearMap.comp_apply,(h.weight n).scale,map_smul,hy,smul_zero]
  intro i t y hy
  rcases fr.1 i with e|e <;> subst i
  · constructor <;> intro n <;> fin_cases n <;>
      simp [h.table.s7.up,h.table.s7.down,h.table.s7.raise,h.table.s7.lower,
        h.table.s5.up,h.table.s5.down,h.table.s5.raise,h.table.s5.lower,
        h.table.s1.up,h.table.s1.down,h.table.s1.raise,h.table.s1.lower,h.z3,h.z4,hy]
  constructor <;> intro n <;> fin_cases n <;>
    simp [h.table.m6.up,h.table.m6.down,h.table.m6.raise,h.table.m6.lower,
      h.table.m2.up,h.table.m2.down,h.table.m2.raise,h.table.m2.lower,
      h.table.m0.up,h.table.m0.down,h.table.m7.up,h.table.m7.down,h.z3,h.z4,hy]

theorem Hexagon.realization (h : Hexagon d s m) (red : G.Reductive) (p : d.RootGroups) :
    ∃ f, Realization (generators p m [s]) F (shortTop s m) f := by
  obtain ⟨f,hf⟩ := h.family red p
  obtain ⟨w,hw⟩ := hf.square red h
  exact ⟨fill f w,hf.minor,hf.table.column (G.separating_of_smooth red.smooth) hw,
    hf.fill_initial red hw,(fill_form hw).trans (twice K _),hf.orbit red h w⟩

theorem Hexagon.test (h : Hexagon d s m) (red : G.Reductive) (hsat : SimpleSaturated d) :
    Nonempty (_root_.PhaseTwo.Parity.RationalTest G) := by
  let := red.domain
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  exact from_columns red hsat (rank.rootGroups hd) m [s] (W := fun x => x = shortTop s m)
    ⟨shortTop s m,rfl⟩ h.separates
    (fun x hx => by change x = shortTop s m at hx; subst x; exact h.realization red _)

/-- The obstruction is realized by an actual involution over the
threefold ring in any of the three small Levi types. This includes
arbitrary extra central torus factors. -/
theorem small_test (red : G.Reductive) {F : G.Flag} {d : F.Data}
    (h : SmallDiagram d) (hsat : SimpleSaturated d) :
    Nonempty (_root_.PhaseTwo.Parity.RationalTest G) := by
  rcases cases_of_small h hsat with hs|⟨_,_,hg⟩
  · exact hs.test red hsat
  exact hg.test red hsat

end
end CharTwo.PhaseTwo.AC
