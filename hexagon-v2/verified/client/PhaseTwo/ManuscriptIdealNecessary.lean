import PhaseTwo.ManuscriptIdealOnto
import PhaseTwo.ManuscriptIdealHighest

/-!
# The necessary lattice condition in Corollary 10.2

A nonzero highest multiplier in the conductor allows both that multiplier and
its products to lift. Taking differences removes the conductor weight. Then
two dominant elements generate an arbitrary element of the moving lattice.
-/
namespace PhaseTwo.ManuscriptIdeal
noncomputable section
open CharTwo CharTwo.Symbol CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.ManuscriptOrdinary
open _root_.PhaseTwo.ManuscriptNormal
open scoped Classical TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {X : G.AlgebraAction B} {Y : G.AlgebraAction C} {i : B →ₐ[K] C}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P}
open CharTwo.Extension.TangentAndRees CharTwo.Extension.FaceData
open CharTwo.Extension.Splitting CharTwo.ExtensionA204.IntegrationDischarge
variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]

open PhaseTwo.Manuscript LeviCheck

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem high_mul {v z : C} (hv : d.weights.Highest Y.rep.onPoints a v)
    (hz : d.weights.Highest Y.rep.onPoints b z) :
    d.weights.Highest Y.rep.onPoints (a+b) (v*z) := by
  refine ⟨d.weight_mul Y hv.1 hz.1,fun u hu => ?_⟩
  rw [Y.act_rep,map_mul,← Y.act_rep,← Y.act_rep,hv.2 u hu,hz.2 u hu]

theorem descended (red : G.Reductive) (x : Null G)
    (J : GoodFiltrationSub d (G.involutionAction red.smooth).rep (ideal red x))
    {z : orbit_normal red x} (hz : d.weights.Highest (orbit_normal_action red x).rep.onPoints a z)
    (hne : z ≠ 0) (hm : z ∈ (group_inclusion red x).range) : ∃ b, a = b - d.w₀ b := by
  let p := (ManuscriptNormal.embed red x).toLinearMap
  let J' : GoodFiltrationSub d (G.involutionAction red.smooth).rep p.ker := by
    dsimp only [p]
    rw [ker]
    exact J
  obtain ⟨z₀,h₀⟩ := hm
  obtain ⟨v,rfl⟩ := (group_model red x).onto z₀
  have hi : (G.involutionAction red.smooth).rep.Intertwines (orbit_normal_action red x).rep p :=
    (Representation.intertwines_points (G.separating_of_smooth red.smooth) _ _ _).mpr
      (fun g y => (on_points (equiv red x) g y).symm)
  obtain ⟨u,hu,hh,heq⟩ :=
    lem_hull_lift_highest_of_good_ker red _ _ p hi J' hz.1 hz.2 ⟨v,h₀⟩
  apply ((top red d).1.support a).mp (show Occurs _ _ _ from ⟨u,?_,hu,hh⟩) |>.2
  intro he
  exact hne (heq.symm.trans (he ▸ map_zero p))

theorem dominant_included (red : G.Reductive) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (J : GoodFiltrationSub d (G.involutionAction red.smooth).rep (ideal red x))
    (ha : d.Dominant a) (hi : ∃ i, a = i - w i) : ∃ j, a = j - d.w₀ j := by
  let := (group_normalization red x).target
  obtain ⟨v,hv,hh⟩ := ((ordinary_weights red d x hn ho).support a).mpr ⟨ha,hi⟩
  obtain ⟨b,c,hc,hhc,hr,hm⟩ := multiplier red d (group_normalization red x)
  obtain ⟨j,hj⟩ := descended red x J hhc hc hr
  obtain ⟨k,hk⟩ := descended red x J (high_mul hhc hh) (mul_ne_zero hc hv) (hm v)
  refine ⟨k-j,?_⟩
  calc
    a = (b+a)-b := by abel
    _ = (k-j) - d.w₀ (k-j) := by rw [hk,hj,map_sub]; abel

theorem necessary (red : G.Reductive) (x : Null G)
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n)
    (J : GoodFiltrationSub d (G.involutionAction red.smooth).rep (ideal red x)) :
    Included d w := by
  intro i
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  obtain ⟨a,b,ha,_,hb,hwb,he⟩ := dominant_differences rank.support hn
    (realized red d x hn ho).1 (open_label red d (expPoint red x).property hn ho).2.2 i
  have hab : d.Dominant (a+b) := fun c hc => by
    rw [add_pair]
    exact add_nonneg (ha c hc) (hb c hc)
  have hbb : d.Dominant (b+b) := fun c hc => by
    rw [add_pair]
    exact add_nonneg (hb c hc) (hb c hc)
  obtain ⟨k,hk⟩ := dominant_included red x hn ho J hab ⟨i+b,by
    rw [map_add,hwb]
    calc
      a + b = (a-b) + (b+b) := by abel
      _ = _ := by rw [← he]; abel⟩
  obtain ⟨j,hj⟩ := dominant_included red x hn ho J hbb ⟨b,by rw [hwb,sub_neg_eq_add]⟩
  refine ⟨k-j,?_⟩
  calc
    i - w i = (a+b)-(b+b) := by rw [he]; abel
    _ = (k-j) - d.w₀ (k-j) := by rw [hk,hj,map_sub]; abel

end
end PhaseTwo.ManuscriptIdeal
