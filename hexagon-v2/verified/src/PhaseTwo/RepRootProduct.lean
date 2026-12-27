import PhaseTwo.RepProductRestrict
import PhaseTwo.RepRootSingle

/-!
# The Lie chart on the actual orbit-closure product at a residual mark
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

theorem RootChart.restrict (redQ : Q.Reductive)
    (hc : RootChart g h ht red e hs hp P b' ψ)
    (hj : JetAt ψ (coneProdOrigin Q)) (hi : ChartInside x z ψ)
    (hd : ringKrullDim (Coord x.property) ≤ ringKrullDim (MvPolynomial (Fin n) (Coord z.property)))
    (hy : u ∈ singlePart d a) (hy' : G.rsq u = 0)
    (hw : w.comp (lieRestrict z) = Q.model.atVector (P.map u))
    (hv : v.comp (lieRestrict x) = G.model.atVector (Fₐ + u)) :
    ∃ φ : Coord x.property →ₐ[K] MvPolynomial (Fin n) (Coord z.property),
      JetAt φ (origin w n) ∧ (origin w n).comp φ = v := by
  let : Algebra.FiniteType K G.Cone := Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  have hu := single_add g h hy hy'
  have hq : Q.rsq (P.map u) = 0 := by
    rw [P.sq _ (flat_subcentral h hs hp (single_fixed g h hy).1.1),hy',map_zero]
  obtain ⟨t,ht'⟩ := jet_axis hj _ hq
  obtain ⟨l,hl⟩ := scalable redQ hq t
  obtain ⟨r,hr⟩ := single_translate (p := p) g red hy hu t
  have hy₁ := (singlePart d a).smul_mem (t : K) hy
  have hy₂ := rsq_smul_zero G (t : K) hy'
  have hy₃ := single_add g h hy₁ hy₂
  obtain ⟨h₁,h₂,h₃⟩ := single_fixed g h hy₁
  have hq' : Q.rsq (P.map ((t : K) • u)) = 0 := by
    rw [map_smul,rsq_smul_zero Q _ hq]
  have he := hc.fixed g h ht red e hs hp P b' ⟨_,h₁⟩ hq' hy₂ h₂ h₃ hy₃
  have htq : coneEval (P.map ((t : K) • u)) hq' =
      coneEval ((t : K) • P.map u) (rsq_smul_zero Q _ hq) := by
    apply AlgHom.ext
    intro y
    obtain ⟨q,rfl⟩ := Q.polyD.restrict_surjective y
    rw [coneEval_poly,coneEval_poly,map_smul]
  change (origin (coneEval (P.map ((t : K) • u)) hq') n).comp ψ = _ at he
  rw [htq] at he
  exact hi.translated red redQ hd hq _ hu hy₃ hw hv l r hl hr ht' he


end PhaseTwo.Rep
