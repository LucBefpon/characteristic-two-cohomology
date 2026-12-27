import PhaseTwo.ManuscriptOrbitMovingTangent
import PhaseTwo.OrbitFieldChainHeight

/-!
# The two stabilizer products in Proposition 8.7

The rank calculation gives a sum of tangent spaces, using the scheme
intersection with the fixed torus. Successive corrections then give
the two products on all test rings, including nonreduced ones.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Vertex CharTwo.Highest CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan
open CharTwo.Extension.OrbitGeometry CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.Integration CharTwo.Extension.Splitting
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Levi
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep _root_.PhaseTwo.Chart
open Module

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {n : G.Point K}
    {w : F.P ≃ₗ[ℤ] F.P} {J : Finset F.P} {X : G.AlgebraAction B} {y : B →ₐ[K] K}
    {D P : G.SubgroupEquations} {T H : Subgroup (G.Point K)}

omit [IsAlgClosed K] in
theorem sum_of_count (hp : D.ideal ≤ P.ideal) (hh : D.ideal ≤ Hull.ideal H)
    (hm : (inter P (closed H)).ideal = (closed T).ideal)
    (he : finrank K (tangent D) + finrank K (subgroupLie T) ≤
      finrank K (tangent P) + finrank K (subgroupLie H)) :
    tangent D ≤ tangent P ⊔ subgroupLie H := by
  let := G.finite_lie
  have hl : tangent P ⊔ subgroupLie H ≤ tangent D := by
    rw [← tangent_closed]
    exact sup_le (tangent_le hp) (tangent_le hh)
  have h := tangent_eq hm
  rw [tangent_inter,tangent_closed,tangent_closed] at h
  have hc := Submodule.finrank_sup_add_finrank_inf_eq (tangent P) (subgroupLie H)
  rw [h] at hc
  exact (Submodule.eq_of_le_of_finrank_le hl (by omega)).ge

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem points_iff (h : D.ideal = P.ideal) (x : G.Point R) :
    x ∈ D.points R ↔ x ∈ P.points R := ⟨fun hx => points_le h.ge hx,fun hx => points_le h.le hx⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem moving_le : D.ideal ≤ (movingStab F n D).ideal :=
  le_sup_of_le_left le_sup_left

structure BorelFactor (F : G.Flag) (n : G.Point K) (D : G.SubgroupEquations)
    (H U : Subgroup (G.Point K)) : Prop where
  overlap : (inter (movingStab F n D) (closed H)).ideal = (closed (fixed_torus F n)).ideal
  full : ∀ {R : Type} [CommRing R] [Algebra K R] (x : G.Point R), x ∈ D.points R →
    ∃ b ∈ (movingStab F n D).points R, ∃ j ∈ (closed H).points R, b*j = x
  borel : ∀ {R : Type} [CommRing R] [Algebra K R] (x : G.Point R),
    x ∈ (closed F.plus).points R ⊓ D.points R ↔
    ∃ b ∈ (movingStab F n D).points R, ∃ u ∈ (closed U).points R, b*u = x

theorem borel_factor (red : G.Reductive) (hn : F.Implements n w.toLinearMap)
    (hi : n^2 = 1) (ho : OpenAt F n) (hj : ∀ a ∈ d.roots, w a = a ↔ a ∈ subsystem d J)
    (hb : (X.schemeStabilizer y).ideal.radical ⊔ Hull.ideal F.plus =
      Hull.ideal (fixed_torus F n ⊔ upperOn d J))
    (hc : G.Connected (X.stabilizer y : Set (G.Point K)))
    (hs : OrbitFieldChain.HeightOne (X.schemeStabilizer y).ideal)
    (he : finrank K (tangent (X.schemeStabilizer y)) =
      finrank K (subgroupLie (X.stabilizer y)) + f_w w)
    (hl : F.rank ≤ finrank K (tangent (movingStab F n (X.schemeStabilizer y))) + a_w w) :
    BorelFactor F n (X.schemeStabilizer y) (X.stabilizer y) (upperOn d J) := by
  rw [X.stabilizer_radical] at hb
  let H := X.stabilizer y
  let D := X.schemeStabilizer y
  let P := movingStab F n D
  let T := fixed_torus F n
  let U := upperOn d J
  have hm : (inter P (closed H)).ideal = (closed T).ideal :=
    moving_overlap red hn hi ho hj hb
  have hh : D.ideal ≤ Hull.ideal H := by rw [← X.stabilizer_radical]; exact Ideal.le_radical
  have ht : tangent D ≤ tangent P ⊔ subgroupLie H := by
    apply sum_of_count moving_le hh hm
    have hr := fixed_rank hn hi
    have ha := a_w_le_r_w w (open_label red d hi hn (open_cell_self ho)).1.involutive
    dsimp only [T,H,D,P]
    rw [f_w] at he
    omega
  have hsq : ∀ a ∈ Hull.ideal H, a^2 ∈ D.ideal := by
    rw [← X.stabilizer_radical]
    exact hs
  have hf {R : Type} [CommRing R] [Algebra K R] (x : G.Point R) (hx : x ∈ D.points R) :
      ∃ b ∈ P.points R, ∃ j ∈ (closed H).points R, b*j = x :=
    factor moving_le hh hc hsq ht hx
  have hu : (inter (closed H) (closed F.plus)).ideal = (closed (T ⊔ U)).ideal := hb
  refine ⟨hm,hf,?_⟩
  intro R _ _ x
  constructor
  · rintro ⟨hx,hx'⟩
    obtain ⟨b,hb',j,hj',rfl⟩ := hf x hx'
    have hbj : j ∈ (closed F.plus).points R := by
      have h := ((closed F.plus).points R).mul_mem
        (((closed F.plus).points R).inv_mem hb'.1.2) hx
      rwa [inv_mul_cancel_left] at h
    have hmem := (points_iff hu j).mp ⟨hj',hbj⟩
    obtain ⟨t,ht',u,hu',rfl⟩ := subgroup_product (D := T) inf_le_left (upper_rising red hj)
      (upperOn_torus d J inf_le_left) hmem
    exact ⟨b*t,(P.points R).mul_mem hb' ((points_iff hm t).mpr ht').1,u,hu',mul_assoc _ _ _⟩
  rintro ⟨b,hb',u,hu',rfl⟩
  have hm' : u ∈ (closed (T ⊔ U)).points R := by
    rw [(closed _).test]
    exact (show Hull.ideal (T ⊔ U) ≤ Hull.ideal U from
      fun _ ha g hg => ha g ((show U ≤ T ⊔ U from le_sup_right) hg)).trans (((closed U).test R u).mp hu')
  obtain ⟨hj',hb''⟩ := (points_iff hu u).mpr hm'
  exact ⟨((closed F.plus).points R).mul_mem hb'.1.2 hb'',
    (D.points R).mul_mem hb'.1.1 (points_le (V := closed H) hh hj')⟩

end PhaseTwo.ManuscriptOrbit
