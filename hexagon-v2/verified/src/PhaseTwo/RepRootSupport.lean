import PhaseTwo.RepRootProduct
import PhaseTwo.RepProductSupport

/-!
# A sufficient support condition for an interval of orbit closures
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
variable [IsAlgClosed K] {F : G.Flag} {d : F.Data} {p : d.RootGroups}
    {a b c : F.P} {u t : G.lie}
    (g : d.DominantRoot a) (h : p.RootSpaces) (ht : F.T.SelfCentralizing)
    (red : G.Reductive)
local notation "αr" => p.root a g.root
local notation "Hₐ" => Root.corootTangent (p.root a g.root)
local notation "Eₐ" => Parameter.vector (Root.plus (p.root a g.root))
local notation "Fₐ" => p.vectors a
local notation "Sh" => g.shifted h

local notation "Top" => secondRoot (αr)

local notation "Tₐ" => p.operatorAt g.root

variable (e : RootEnds g h)

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}
    (hs : Function.Surjective π)
    (hp : ∀ b, π b = 0 ↔ Lattice.pair b (d.coroot a) = 0)
local notation "Sₐ" => subtorus F.T hs
local notation "Jₐ" => Torus.central (subtorus F.T hs) ⊤

open _root_.PhaseTwo.Residual
variable {Q : AffineGroup K B} (P : LieProjection (subtorus F.T hs) Q)

variable [Algebra.FiniteType K B] {n : ℕ}
    (b' : Basis (Fin n) K (e.params × orbitImage (p.vectors a)))
    {ψ : G.Cone →ₐ[K] coneProd Q n}
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open CharTwo.Extension.Integration _root_.PhaseTwo.Orbit _root_.PhaseTwo.Span
open CharTwo.AffineGroup.AlgebraAction CharTwo.ExtensionA204.FaceAndDoubleRees
variable {x : Null G} {z : Null Q}
    {w : Coord z.property →ₐ[K] K} {v : Coord x.property →ₐ[K] K}

variable {W : Q.Flag} {U : Set (Q.Point K)} {J : Subgroup (G.Point K)}

def Supported (J : Subgroup (G.Point K)) (P : LieProjection (subtorus F.T hs) Q)
    (l : Q.Point K) (z : Null Q) : Prop :=
  ∃ k : G.Point K, ∀ y : rootVariable (αr), P.map y.val = localAd l z.val →
    ∀ t : e.params, localAd k (rootLift g h e (y,t)) ∈ subgroupLie J

omit [Algebra.FiniteType K B] in
include ht red hp in
theorem rootLift_null (y : rootVariable (αr)) (t : e.params)
    (hy : Q.rsq (P.map y.val) = 0) : G.rsq (rootLift g h e (y,t)) = 0 := by
  let s := rootSlice g h ht red e
  have hz : s.sq (y,t) = 0 := Prod.ext
    ((projection_square g h ht red hs hp P y).mpr hy) rfl
  exact (s.square _).trans ((congrArg _ hz).trans (map_zero _))

theorem RootChart.inside (hc : RootChart g h ht red e hs hp P b' ψ)
    (hJ : ∀ y ∈ subgroupLie J, G.rsq y = 0 → y ∈ _root_.PhaseTwo.Span.closure x)
    (s : Q.Smooth) (hd : BorelDenseAt s W z.property) (hU : UpperDense W U)
    (hS : ∀ l ∈ U, Supported g h e hs J P l z) : ChartInside x z ψ := by
  apply chart_inside_family s hd hU
  intro c hmk
  obtain ⟨l,hl,he⟩ := hmk
  obtain ⟨k,hk⟩ := hS _ hl
  obtain ⟨y,t,r,b,hy,hc'⟩ := hc.orbit g h ht red e hs hp P b' c
  refine ⟨_,closure_action red r b ?_,hc'⟩
  have hsq := coneProd_sq Q b' c
  rw [← hy] at hsq
  apply closure_supported red hJ (rootLift_null g h ht red e hs hp P y t hsq)
  apply hk y _ t
  rw [hy,coneProdVec,he]
  exact coordVec_atVec Q.lieBasis _


end PhaseTwo.Rep
