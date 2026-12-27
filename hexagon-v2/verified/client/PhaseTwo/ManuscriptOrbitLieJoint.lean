import PhaseTwo.ManuscriptOrbitLieAdjusted

/-!
# The torus and tangent sum at the printed Lie representative

The overlap of the moving Borel stabilizer and the reduced stabilizer
is the fixed torus. The same rank comparison as in Proposition 8.7
therefore eliminates every other weight in the correction problem.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.LieTranslation

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Vertex
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.ManuscriptStabilizer
open scoped Classical TensorProduct
open Algebra.TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K A B C R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {Y : AffineGroup K A} {D : AffineGroup K B} {G : AffineGroup K C}
    {z : Y.Point B} {π : Y.Hom G}


open CharTwo.Lattice CharTwo.Geometric CharTwo.Stabilizer
open _root_.PhaseTwo.Chart _root_.PhaseTwo.Residual
open CharTwo.Extension.WeylInvolutions CharTwo.Symbol CharTwo.Highest

variable {U : Y.SubgroupEquations} {J H : Subgroup (Y.Point K)} {f : Y.Point K}
    {r : ℕ} {T : Y.Torus r} {t : TorusPoints K r}
    {I : Ideal R} {g : Y.Point R} {v : Y.lie}

open CharTwo.Symbol.Jets
open CharTwo.AstraSprint.Levi CharTwo.Extension.Splitting CharTwo.Extension.FaceData
variable {F : Y.Flag} {d : F.Data} {n : Y.Point K} {w : F.P ≃ₗ[ℤ] F.P}
    {FD : D.Flag} {dD : FD.Data} {ι : D.Hom Y} {e : FD.P ≃ₗ[ℤ] F.P}

open _root_.PhaseTwo.ManuscriptLate.ConeDescent
open CharTwo.Extension.FaceCartan CharTwo.Extension Module
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {redY : Y.Reductive} {red : G.Reductive} {y : Null Y} {x : Null G}
    {J₀ : Finset F.P}

theorem torus_joint (redY : Y.Reductive) (redD : D.Reductive) (hι : IsLevi ι)
    (h : RootPosition d ι dD e w) (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1)
    (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J₀)
    (hl : ∀ v, ι.tangent v ∈ subgroupLie (moving_group F n))
    (r : dD.CascadeParameters) :
    let y := lieImage ι ⟨r.X,(r.manuscript redD).2.1⟩
    ∃ (s : ℕ) (T : Y.Torus s), T.τ.range ≤ reduced redY y ∧
      T.central ⊤ = moving_group F n ∧
      tangent (stab redY y) ≤ joint (T.central ⊤) (reduced redY y) := by
  intro y
  let U := stab redY y
  let J := reduced redY y
  let z := psiPoint redY ⟨n,hi⟩
  let := Multiplicity.lie_finite redY y
  let := Multiplicity.group_finite redY z
  obtain ⟨_,hc,_,hb,_⟩ := paired_factors redY redD hι h hn hi ho hj hl r
  have hh : U.ideal ≤ Hull.ideal J := by
    unfold J reduced
    rw [← stabilizer_radical]
    exact Ideal.le_radical
  have hm : (inter (movingStab F n U) (closed J)).ideal = (closed (fixed_torus F n)).ideal :=
    hb.overlap
  have hu : tangent U ≤ tangent (movingStab F n U) ⊔ subgroupLie J := by
    apply sum_of_count moving_le hh hm
    have hr := fixed_rank hn hi
    have ha := a_w_le_r_w w (open_label redY d hi hn (open_cell_self ho)).1.involutive
    have he : finrank K (tangent U) = finrank K (subgroupLie J) + f_w w := hc.tangent_excess
    have hl' : F.rank ≤ finrank K (tangent (movingStab F n U)) + a_w w :=
      lie_lower redY redD hι h hn hi hl r
    rw [f_w] at he
    omega
  obtain ⟨s,σ,hσ,_,hτ⟩ := fixed_quotient hn (action_involutive hn ((invol_iff _).mp hi))
  let T := subtorus F.T hσ
  have hL : T.central ⊤ = moving_group F n := by rw [moving_group,← hτ,Torus.central_top]
  refine ⟨s,T,?_,hL,?_⟩
  · rw [show T.τ.range = _ from hτ,reduced,← schemeStabilizer_field]
    intro f hf
    have hv : f ∈ (closed (fixed_torus F n)).points K :=
      ((closed _).test K f).mpr (fun _ ha => ha _ hf)
    exact ((points_iff hm f).mpr hv).1.1.1
  rw [hL]
  unfold joint
  refine hu.trans (sup_le_sup ?_ le_rfl)
  rw [movingStab,tangent_inter,tangent_closed]
  exact inf_le_right

end PhaseTwo.ManuscriptOrbit.LieTranslation
