import PhaseTwo.RepRootLeviSupport
import PhaseTwo.RepRootSupport

/-!
# Support via a lift in the larger Levi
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

include ht red hp ha in
theorem larger_covered (hl : SliceMoves g h hs l)
    (hu : u ∈ V₊) (hu' : u ∈ subgroupLie Jₐ) (hz : G.rsq u = 0)
    (hP : P.map (localAd l u) = localAd l' z.val) :
    Supported g h e hs L₊ P l' z := by
  refine ⟨l⁻¹,?_⟩
  intro y hy t
  apply larger_block g h red e hs hτ ha hl hu hu' hz y _ t
  have hm := subcentral_null_flat g h ht hs hp (subgroupLie_ad hu' hl.central)
    (by rw [localAd_sq,hz,map_zero])
  apply (projection_kernel g h hs hp P ((d.flatSpace a).sub_mem y.property.1 hm)).mp
  rw [map_sub,hy,hP,sub_self]


end PhaseTwo.Rep
