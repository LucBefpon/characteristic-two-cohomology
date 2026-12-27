import PhaseTwo.RepRootBase
import PhaseTwo.RepDescent

/-!
# Identifying the transverse torus of a single reflection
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


omit [Algebra.FiniteType K A] in
theorem root_anti (r : d.Root a) (ha : a ∈ d.roots) :
    ∃ (s : ℕ) (π : F.P →ₗ[ℤ] CharTwo.Lattice s) (hs : Function.Surjective π),
      Anti F (reflEquiv d a ha) r.n hs :=
  anti_exists (w := reflEquiv d a ha) r.implements r.inv

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem root_anti_kernel {n : G.Point K} (ha : a ∈ d.roots)
    (anti : Anti F (reflEquiv d a ha) n hs) (x : F.P) :
    π x = 0 ↔ Lattice.pair x (d.coroot a) = 0 := by
  rw [anti.kernel,refl_apply,sub_eq_self,smul_eq_zero,or_iff_left ((d.positive _).mp ha).1]

theorem lie_projection_of_inner {r : ℕ} (T : G.Torus r)
    (sep : (Hull.scheme (transverse T)).separating)
    [Algebra.FiniteType K ((Hull.scheme (transverse T)).rightInvariants (inner T).τ.range)] :
    ∃ P : LieProjection T (Residual.quotientGroup sep (inner_central T)),
      ∀ x, P.map ((Hull.incl (transverse T)).tangent x) =
        (projection sep (inner_central T)).tangent x :=
  lie_projection_of_maps T (inner T) (Hull.incl (transverse T)) (Hull.onto _)
    (projection sep (inner_central T)) (fun _ => rfl) (Hull.tangent _)
    (tangent_kernel sep (inner_central T)) (null_lift sep (inner_central T)).2


end PhaseTwo.Rep
