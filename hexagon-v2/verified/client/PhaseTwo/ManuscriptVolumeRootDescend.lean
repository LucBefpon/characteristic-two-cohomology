import PhaseTwo.ManuscriptVolumeRootOutside
import PhaseTwo.ManuscriptVolumeRootTrace
import PhaseTwo.ManuscriptVolumeRootTest
import PhaseTwo.ManuscriptVolumeRootLinear

/-!
# The normalized Jacobian descends across the whole stabilizer
-/
namespace PhaseTwo.ManuscriptVolume
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Cartier
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines CharTwo.AstraSprint.TheoremD CharTwo.AstraSprint.Levi
open CharTwo.Extension.Integration CharTwo.Extension.OrbitGeometry CharTwo.Extension.Splitting
open CharTwo.ExtensionA204.OrbitAndOrdinary CharTwo.Extension.WeylInvolutions CharTwo.Extension.FaceData
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.DefectGood
open scoped Classical TensorProduct Matrix
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 190000

variable {K A B : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {a b : F.P} {J P : Finset F.P}
    {L : AffineGroup K B} {FL : L.Flag} {dL : FL.Data} {ι : L.Hom G}
    {e : FL.P ≃ₗ[ℤ] F.P}

open CharTwo.Vertex CharTwo.Highest CharTwo.Extension
open _root_.PhaseTwo.ManuscriptOrbit _root_.PhaseTwo.Chart Module
variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

variable {p : dL.RootGroups} {q : d.RootGroups}
    {s : Pos dL → (↥dL.cascade → K)} {t : Tor dL → (Fin FL.rank → K)}

variable {I : Type} [Fintype I] {H : Subgroup (G.Point K)} {D : G.lie →ₗ[K] G.lie}
    {v : I → G.lie}

def Descends (v : I → G.lie) (U : Subalgebra K A) : Prop :=
  ∀ u : I → U, (Matrix.of fun i j => field G (v j) (u i).val).det ∈ U

def UnitAtOne (v : I → G.lie) (U : Subalgebra K A) : Prop :=
  ∃ u : I → U, G.ε (Matrix.of fun i j => field G (v j) (u i).val).det = 1

theorem descends (red : G.Reductive) (h : RootPosition d ι dL e w)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (hp : p.RootSpaces)
    (ho : (∑ i : outside d J dL e, i.val) ∈ Submodule.span ℤ (levi_cascade dL e : Set F.P))
    (hH : Trivial H (fixed_torus F n)) (hl : fixed_torus F n ≤ H)
    (hD : subgroupLie H ⊔ extra ι p = D.ker)
    (hv : Frame D (vec ι q p e J s t))
    (hx : UnitAtOne (vec ι q p e J s t) (stationary H D.ker)) :
    Descends (vec ι q p e J s t) (stationary H D.ker) := by
  let f := vec ι q p e J s t
  obtain ⟨x,hx⟩ := hx
  have hh := fixed_det hv hH hl (torus_det h hn hi ho D.ker p q s t) (x := x) hx
  intro u
  change jac f u ∈ stationary H D.ker
  refine ⟨hh u,?_⟩
  intro z hz
  have hle : extra ι p ≤ D.ker := le_sup_right.trans hD.le
  rw [← hD,extra] at hz
  obtain ⟨j,hj,z',hz',rfl⟩ := Submodule.mem_sup.mp hz
  obtain ⟨l,hl',a,ha,rfl⟩ := Submodule.mem_sup.mp hz'
  have hk : l ∈ D.ker := (le_sup_left.trans hle :
    (dL.orbitAlpha K).ker.map (axes ι FL) ≤ D.ker) hl'
  have hk' : a ∈ D.ker := (le_sup_right.trans hle :
    (dL.orbitPsi K).ker.map (rising ι p) ≤ D.ker) ha
  obtain ⟨M,hm,hm'⟩ := axis_trace h hl' ho D.ker p q s t
  obtain ⟨b,_,rfl⟩ := ha
  have hn' := nil_deriv hv u hk' (rising_nil hp ι b)
  rw [map_add,LinearMap.add_apply,fixed_deriv (G.separating_of_smooth red.smooth) (hh u) hj,
    zero_add,map_add,LinearMap.add_apply,hn',add_zero,differentiate hk hm,hm',zero_smul]

theorem integral (red : G.Reductive) (y : Null G) (h : RootPosition d ι dL e w)
    (hn : F.Implements n w.toLinearMap) (hi : n^2 = 1) (hp : p.RootSpaces)
    (ho : (∑ i : outside d J dL e, i.val) ∈ Submodule.span ℤ (levi_cascade dL e : Set F.P))
    (hH : Trivial (stab red y) (fixed_torus F n)) (hl : fixed_torus F n ≤ stab red y)
    (hD : subgroupLie (stab red y) ⊔ extra ι p = (G.model.ad y.val).ker)
    (hv : Frame (G.model.ad y.val) (vec ι q p e J s t)) :
    ∀ u : Idx d J dL e → S red y, jac (vec ι q p e J s t) u ∈ S red y := by
  obtain ⟨a,ha⟩ := linear_test red y hv
  have hx : UnitAtOne (vec ι q p e J s t) (S red y) := ⟨fun i => form red y (a i),ha⟩
  change Descends (vec ι q p e J s t) (S red y)
  rw [S_eq] at hx ⊢
  exact descends red h hn hi hp ho hH hl hD hv hx

end
end PhaseTwo.ManuscriptVolume
