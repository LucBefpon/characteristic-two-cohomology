import PhaseTwo.DLineTest
import PhaseTwo.DLineScalar
import PhaseTwo.RepDOpen

/-! # The orbit stabilizers as actual conjugation and adjoint centralizers -/

namespace PhaseTwo.DLine
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AstraSprint Polynomial
open CharTwo.AstraSprint.Lines CharTwo.Extension.Splitting CharTwo.Extension.Integration
set_option autoImplicit false
set_option maxHeartbeats 620000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}


open CharTwo.AstraSprint.TheoremD CharTwo.Extension.OrbitGeometry
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open CharTwo.OrbitOpen

variable {B C R : Type} [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    [CommRing R] [Algebra K R]

theorem model_stabilizer {Y : G.AlgebraAction B} {y : B →ₐ[K] K}
    {Z : G.AlgebraAction C} {z : C →ₐ[K] K} {π : B →ₐ[K] C}
    (m : Model Y y Z z π) (sep : G.separating) :
    (Z.schemeStabilizer z).points R = (Y.schemeStabilizer y).points R := by
  apply Subgroup.ext
  intro g
  rw [← SubgroupEquations.range,← SubgroupEquations.range,
    schemeStabilizer_test,schemeStabilizer_test,← orbitAt_comp,← orbitAt_comp]
  constructor
  · intro h
    apply AlgHom.ext
    intro b
    have hb := DFunLike.congr_fun h (π b)
    rw [AlgHom.comp_apply,AlgHom.comp_apply,compare_pull sep m.equiv m.base,m.base] at hb
    exact hb
  intro h
  apply AlgHom.ext
  intro c
  obtain ⟨b,rfl⟩ := m.onto c
  rw [AlgHom.comp_apply,AlgHom.comp_apply,compare_pull sep m.equiv m.base,m.base]
  exact DFunLike.congr_fun h b

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (red : G.Reductive) (x : Null G)

theorem lie_stabilizer (g : G.Point R) :
    g ∈ ((closureAction red.smooth x.property).schemeStabilizer (atRep x.property)).points R ↔
      G.adj g⁻¹ (G.scalarLie R x.val) = G.scalarLie R x.val := by
  rw [model_stabilizer (cone_model red.smooth x.property) (G.separating_of_smooth red.smooth)]
  exact cone_stabilizer_test red.smooth _ _ g

theorem group_stabilizer (g : G.Point R) :
    g ∈ ((groupAction red x).schemeStabilizer (groupPoint red x)).points R ↔
      g * base R (expPoint red x).val * g⁻¹ = base R (expPoint red x).val := by
  rw [model_stabilizer (group_model red x) (G.separating_of_smooth red.smooth)]
  exact involution_stabilizer_test _ _ red.smooth g

def CentralAt : Prop := ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
  G.adj g⁻¹ (G.scalarLie S x.val) = G.scalarLie S x.val →
    g * base S (expPoint red x).val * g⁻¹ = base S (expPoint red x).val

def CentralLine : Prop := ∀ (S : Type) [CommRing S] [Algebra K S] (g : G.Point S),
  G.adj g⁻¹ (G.scalarLie S x.val) = G.scalarLie S x.val →
    ∀ p : (additiveLine K).Point S, g * (curve red x).point p * g⁻¹ = (curve red x).point p

theorem central_at (h : FixesKernelAt red x) : CentralAt red x := by
  have hs : EqualSchemeStabilizers red x := ((open_orbit_tests red x).out 3 8).mp h
  intro S _ _ g hg
  apply (group_stabilizer red x g).mp
  rw [hs]
  exact (lie_stabilizer red x g).mpr hg

theorem central_line (h : FixesKernelAt red x) : CentralLine red x := by
  intro S _ _ g hg
  apply centralize_scalar (curve red x) (additiveLine_separating K) g
  intro p
  rw [← linePoint_eval p,at_scalar]
  by_cases ht : p.eval X = 0
  · rw [ht,line_zero,base_one,mul_one,mul_inv_cancel]
  apply central_at red (scale x (p.eval X))
    ((fixes_iff_scale red x ht).mp ((all_scalars red x).mpr h _)) S g
  change G.adj g⁻¹ (G.scalarLie S (p.eval X • x.val)) = _
  rw [scaled_lie,scaled_adj,hg]
  exact (scaled_lie x.val (p.eval X)).symm

theorem at_of_line (h : CentralLine red x) : CentralAt red x := by
  intro S _ _ g hg
  have he := h S g hg (base S (linePoint K 1))
  have eq : (curve red x).point (base S (linePoint K 1)) = base S (expPoint red x).val := by
    change base S ((curve red x).point (linePoint K 1)) = _
    rw [at_scalar,line_one]
  rwa [eq] at he


end
end PhaseTwo.DLine
