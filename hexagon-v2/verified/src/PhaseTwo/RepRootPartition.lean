import PhaseTwo.RepRootMiddle
import PhaseTwo.RepRootFamily
import PhaseTwo.RepRootFactors
import PhaseTwo.RepFixedRoot
import PhaseTwo.RepStabilizer
import PhaseTwo.IntervalBasis

/-!
# Dense Borel support by partition of the residual positive roots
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
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.Rigidity
open CharTwo.ExtensionA204.IntegrationDischarge
open _root_.PhaseTwo.Chart
variable {w v : F.P ≃ₗ[ℤ] F.P} {n y : G.Point K}
    {D : M.Flag} {dM : D.Data} {m₀ : M.Point K} {μ : D.P ≃ₗ[ℤ] D.P}
    {ρ : F.P →ₗ[ℤ] D.P} {hρ : Function.Surjective ρ}
    {eM : M.Hom G} {α : M.Hom Q} {V : Q.Flag}
    (anti : Anti F w n hs) (plus₀ : Plus F w n hρ) (plus' : Plus F v y hτ)
    (emb : FixedEmbedding F n hs eM) (base : FixedBase d w eM dM ρ)
    (lab : Label F D eM n y m₀ μ) (res : ∀ b, ρ (v b) = μ (ρ b))
    (hv : WeylInvolution d v) (hva : v a = -a) (ho : Omega d v = ∅)
    [Algebra.FiniteType K S] (redM : M.Reductive)
local notation "H₁" => Subgroup.comap (Hom.point (R := K) eM) (sliceGroup g h hs)
local notation "H₂" => Subgroup.comap (Hom.point (R := K) eM) (transverse (subtorus F.T hτ))
local notation "H₃" => Subgroup.centralizer (singleton m₀ : Set (M.Point K))

include ht hp anti plus₀ plus' emb base lab res hv hva ho redM in
theorem partition_dense (he : V.plus = D.plus.map α.point) :
    UpperDense V (α.point '' (threeFamily D H₁ H₂ H₃)) := by
  let := redM.domain
  obtain ⟨rank,hd⟩ := root_structure K M redM D dM
  let pM := rank.rootGroups hd
  apply three_dense (rank.spaces hd) rank.central H₁ H₂ H₃ α he
  · rintro _ ⟨t,rfl⟩
    rw [Subgroup.mem_comap,base.placement]
    exact torus_subcentral F.T hτ ⟨_,rfl⟩
  intro c hc
  obtain ⟨b,hb,hf,rfl⟩ := (base.positive _).mp hc
  let qM := (pM.root _ hc).plus
  let q₀ := base.pushParameter anti plus₀ emb hf qM
  by_cases hm : d.StringCenter a b
  · right
    rcases middle_dichotomy g hv hva ho hm with hfix|hneg
    · right
      intro t
      apply fixed_iff.mpr
      have hx := res b
      rw [hfix] at hx
      have hs' : ρ b ∈ fixedRoots dM μ :=
        Finset.mem_filter.mpr ⟨(dM.mem_signedRoots _).mpr (Or.inl hc),hx.symm⟩
      have he' := fixed_parameter_commutes (rank.spaces hd) hd lab.imp
        ((invol_iff _).mpr lab.inv) hs' qM t
      rw [lab.inv] at he' ⊢
      exact he'
    left
    exact line_subcentral hτ ((plus'.kernel b).mpr hneg) q₀
  left
  exact single_moves g h ht hs hp q₀ hb ((hp b).mp ((anti.kernel b).mpr hf)) hm


variable [Algebra.FiniteType K B]
omit [Algebra.FiniteType K S] in
include ht hp ha red in
theorem partition_support
    (hr : ι.tangent.range = subgroupLie Jₐ)
    (hP : ∀ x, P.map (ι.tangent x) = q.tangent x)
    (hY : N.rsq Y = 0) (hY' : q.tangent Y = z.val) (hY'' : ι.tangent Y ∈ V₊)
    (redQ : Q.Reductive) (hz : (expPoint redQ z).val = (q.comp k).point m₀) (D : M.Flag) :
    ∀ l ∈ (q.comp k).point '' (threeFamily D
      ((sliceGroup g h hs).comap (ι.comp k).point)
      ((transverse (subtorus F.T hτ)).comap (ι.comp k).point) H₃),
      Supported g h e hs L₊ P l z := by
  rintro _ ⟨_,⟨_,⟨i,hi,j,hj,rfl⟩,t,ht',rfl⟩,rfl⟩
  apply supported_factors g h ht red e hs hp P hτ ha ι q k hr hP hY hY' hY'' i j t hi.2 hj.2
  apply (stabilizer_expPoint_eq redQ z _).mp
  have hh := (Subgroup.mem_centralizer_singleton_iff.mp ht'.2).map (q.comp k).point
  rw [hz,hh.eq,mul_inv_cancel_right]

end PhaseTwo.Rep
