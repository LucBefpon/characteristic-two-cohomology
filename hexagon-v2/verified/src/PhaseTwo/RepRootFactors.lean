import PhaseTwo.RepRootCovered

/-!
# Three factors acting on a lifted residual label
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

local notation "Up" => g.up h
variable {l m : G.Point K}
open _root_.PhaseTwo.Interval
variable {r : ℕ} {τ : F.P →ₗ[ℤ] CharTwo.Lattice r}
    (hτ : Function.Surjective τ) (ha : τ a = 0)
local notation "S₊" => subtorus F.T hτ
local notation "L₊" => transverse (subtorus F.T hτ)
local notation "V₊" => subgroupLie (transverse (subtorus F.T hτ))
open CharTwo.Extension.Integration CharTwo.AstraSprint.Lines
variable {z : Null Q} {l' : Q.Point K}
variable {N : AffineGroup K R} {M : AffineGroup K S}
    (ι : N.Hom G) (q : N.Hom Q) (k : M.Hom N) {Y : N.lie}

include ht red hp ha in
theorem supported_factors
    (hr : ι.tangent.range = subgroupLie Jₐ)
    (hP : ∀ x, P.map (ι.tangent x) = q.tangent x)
    (hY : N.rsq Y = 0) (hY' : q.tangent Y = z.val) (hY'' : ι.tangent Y ∈ V₊)
    (i j t : M.Point K)
    (hi : (ι.comp k).point i ∈ sliceGroup g h hs)
    (hj : (ι.comp k).point j ∈ L₊)
    (ht' : localAd ((q.comp k).point t) z.val = z.val) :
    Supported g h e hs L₊ P ((q.comp k).point (i*j*t)) z := by
  let b := localAd (k.point j) Y
  have hb : ι.tangent b ∈ V₊ := by
    unfold b
    rw [Hom.adjoint_map]
    exact subgroupLie_ad hY'' hj
  have hb' : ι.tangent b ∈ subgroupLie Jₐ := hr ▸ LinearMap.mem_range_self _ _
  have hb'' : G.rsq (ι.tangent b) = 0 := by
    have hn : N.rsq b = 0 := by rw [localAd_sq,hY,map_zero]
    exact (ι.tangent_sq b).symm.trans (by change ι.tangent (N.rsq b) = 0; rw [hn,map_zero])
  apply larger_covered g h ht red e hs hp P hτ ha hi hb hb' hb''
  change P.map (localAd (ι.point (k.point i)) (ι.tangent b)) = _
  rw [← Hom.adjoint_map,hP,Hom.adjoint_map,show b = localAd (k.point j) Y from rfl,
    Hom.adjoint_map,hY',map_mul,map_mul,localAd_mul,ht',localAd_mul]
  rfl


end PhaseTwo.Rep
