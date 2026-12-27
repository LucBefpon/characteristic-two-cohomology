import PhaseTwo.DOrbitGeometry
import PhaseTwo.RepGoodKernel

/-!
# Theorem D for every paired orbit

A label is supplied by any representative of a Bruhat cell containing
the open Borel orbit. The final three criteria strengthen the filtration
and root theoretic formulations and allow intermediate rings.
-/
namespace PhaseTwo
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.ChowObstruction
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines
open CharTwo.AstraSprint.Orbit CharTwo.PhaseTwo.AC
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Rep
open _root_.PhaseTwo.Criteria
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {w : F.P ≃ₗ[ℤ] F.P}

def OrbitGoodNormalization (red : G.Reductive) (x : Null G) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : Algebra K R) (Y : G.AlgebraAction R)
    (i : Coord x.property →ₐ[K] R), Normalizes (closureAction red.smooth x.property) Y i ∧
    ∀ (F : G.Flag) (d : F.Data), ∃ J : d.GoodFiltration Y,
      J.Rational (G.separating_of_smooth red.smooth)

theorem orbit_good_normalization (red : G.Reductive) (d : F.Data) (x : Null G) :
    OrbitGoodNormalization red x ↔ Rep.GoodNormalization d (closureAction red.smooth x.property) := by
  constructor
  · rintro ⟨R,_,_,Y,i,hi,hg⟩
    exact ⟨R,inferInstance,inferInstance,Y,i,hi,⟨(hg F d).choose⟩⟩
  intro hg
  obtain ⟨i,hi,_⟩ := common_orbit_normalization red x ((orbit_good_iff red x d).mp hg)
  exact ⟨orbit_normal red x,inferInstance,inferInstance,orbit_normal_action red x,i,hi,
    fun _ b => orbit_normal_good red x b⟩

theorem theoremD_label (red : G.Reductive) (d : F.Data) (x : Null G) :
    ∃ (n : G.Point K) (v : F.P ≃ₗ[ℤ] F.P), F.Implements n v.toLinearMap ∧
      OpenCell F (expPoint red x).val n ∧
      ∀ (m : G.Point K) (w : F.P ≃ₗ[ℤ] F.P), F.Implements m w.toLinearMap →
        OpenCell F (expPoint red x).val m → v = w := by
  obtain ⟨g,hg,v,hn,_⟩ := exists_unobstructed red d x
  have h : OpenCell F (expPoint red x).val (expPoint red (tr x g)).val := by
    refine ⟨1,F.plus.one_mem,1,F.plus.one_mem,?_⟩
    rw [one_mul,mul_one]
    exact ⟨isConj_iff.mpr ⟨g,(expPoint_equivariant red g x).symm⟩,hg⟩
  exact ⟨_,v,hn,h,fun _ _ hm ho => open_cell_unique red d hn hm h ho⟩

theorem theoremD_orbit (red : G.Reductive) (d : F.Data) (x : Null G) {n : G.Point K}
    (hn : F.Implements n w.toLinearMap) (ho : OpenCell F (expPoint red x).val n) :
    let H := moving_group F n
    ∃ redL : (Hull.scheme H).Reductive, IsLevi (Hull.incl H) ∧ F.T.τ.range ≤ H ∧
      (∃ (FL : (Hull.scheme H).Flag) (dL : FL.Data) (e : FL.P ≃ₗ[ℤ] F.P),
        RootPosition d (Hull.incl H) dL e w) ∧
      List.TFAE [OrbitRational red x, OrbitIso red x, FixesKernelAt red x, TypeACEtaleCover redL,
        OrbitGoodNormalization red x, OrbitAbstract red x, OrbitStable red x, OrbitContract red x,
        CascadeCorootsMod2Indep redL, Rep.GoodNormalization d (closureAction red.smooth x.property),
        GoodIntermediate d (closureAction red.smooth x.property)] := by
  obtain ⟨redL,hι,ht,hp,hc,he⟩ := at_open_cell red d x hn ho
  refine ⟨redL,hι,ht,hp,?_⟩
  tfae_have 1 ↔ 3 := orbit_rational_iff red x
  tfae_have 2 ↔ 3 := orbit_iso_iff red x
  tfae_have 3 ↔ 4 := he
  tfae_have 5 ↔ 10 := orbit_good_normalization red d x
  tfae_have 3 ↔ 6 := (orbit_geometry red x).out 1 2
  tfae_have 3 ↔ 7 := (orbit_geometry red x).out 1 3
  tfae_have 3 ↔ 8 := (orbit_geometry red x).out 1 4
  tfae_have 3 ↔ 9 := hc
  tfae_have 10 ↔ 3 := orbit_good_iff red x d
  tfae_have 11 ↔ 3 := orbit_intermediate_iff red x d
  tfae_finish

end
end PhaseTwo
