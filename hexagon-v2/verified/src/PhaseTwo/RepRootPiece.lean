import PhaseTwo.RepRootPartition
import PhaseTwo.RepRootCount
import PhaseTwo.RepRootProduct
import PhaseTwo.RepRootAnti
import PhaseTwo.IntervalSupport

/-!
# Restricting the Lie slice at a matched label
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

    [Algebra.FiniteType K S] [Algebra.FiniteType K B]
    {j : V.P →ₗ[ℤ] F.P} {ν : V.P ≃ₗ[ℤ] V.P} {x : Null G}
open CharTwo.AstraSprint.Orbit _root_.PhaseTwo.Span _root_.PhaseTwo.Orbit
open CharTwo.ExtensionA204.OrbitAndOrdinary
local notation "wₐ" => reflEquiv d a g.root
local notation "dₐ" => p_w d (reflEquiv d a g.root) + r_w (reflEquiv d a g.root)


include h ht in
theorem root_partition_product
    (anti : Anti F wₐ n hs) (plus₀ : Plus F wₐ n hρ) (plus' : Plus F v y hτ)
    (emb : FixedEmbedding F n hs (ι.comp k)) (base : FixedBase d wₐ (ι.comp k) dM ρ)
    (redM : M.Reductive) (redQ : Q.Reductive) (dQ : V.Data)
    (lab : Matched d wₐ v n y (ι.comp k) (q.comp k) dM dQ ρ j m₀ μ ν)
    (he : V.plus = D.plus.map (q.comp k).point) (hz : (expPoint redQ z).val = (q.comp k).point m₀)
    (hy : IsConj (expPoint red x).val y) (hy' : OpenAt F y)
    (hv : F.Implements y v.toLinearMap)
    (hr : ι.tangent.range = subgroupLie Jₐ)
    (hP : ∀ b, P.map (ι.tangent b) = q.tangent b)
    (hY : N.rsq Y = 0) (hY' : q.tangent Y = z.val) (hY'' : ι.tangent Y ∈ V₊)
    (hd : ringKrullDim (Coord x.property) ≤ ringKrullDim (MvPolynomial (Fin dₐ) (Coord z.property)))
    (Y₀ : N.lie) (hs₀ : ι.tangent Y₀ ∈ singlePart d a) (hy₀ : N.rsq Y₀ = 0)
    {b : Coord z.property →ₐ[K] K} {c : Coord x.property →ₐ[K] K}
    (hb : b.comp (lieRestrict z) = Q.model.atVector (q.tangent Y₀))
    (hc : c.comp (lieRestrict x) = G.model.atVector (Fₐ + ι.tangent Y₀)) :
    ∃ φ : Coord x.property →ₐ[K] MvPolynomial (Fin dₐ) (Coord z.property),
      JetAt φ (origin b dₐ) ∧ (origin b dₐ).comp φ = c := by
  have hp := root_anti_kernel hs g.root anti
  obtain ⟨rank,hr'⟩ := root_structure K G red F d
  obtain ⟨e,⟨b'⟩⟩ := root_basis g h ht red
  obtain ⟨ψ,hj,_,hc'⟩ := root_chart g h ht red e hs hp P b' rank hr'
  have hi : y^2 = 1 := by
    have hh := hy.pow 2
    rwa [(expPoint red x).property,isConj_one_right] at hh
  have ha : v a = -a := lab.nested a (by
    rw [refl_apply,g.two,two_zsmul]
    abel)
  have hu := partition_dense g h ht hs hp hτ anti plus₀ plus' emb base lab.label lab.restriction
    (weyl_of_normalizer red d hv ((invol_iff _).mp hi)) ha (open_omega_empty red d hi hv hy')
    redM he
  have hs' := partition_support g h ht red e hs hp P hτ ((plus'.kernel _).mpr ha)
    ι q k hr hP hY hY' hY'' redQ hz D
  have hJ := supported_closure red d hy hv plus'
  have hd' := borel_dense redQ dQ z (by rw [hz]; exact lab.dense)
  have hi' := RootChart.inside g h ht red e hs hp P b' hc' hJ redQ.smooth hd' hu hs'
  have hz₀ : G.rsq (ι.tangent Y₀) = 0 := by
    apply (ι.tangent_sq Y₀).symm.trans
    change ι.tangent (N.rsq Y₀) = 0
    rw [hy₀,map_zero]
  exact RootChart.restrict g h ht red e hs hp P b' redQ hc' hj hi' hd hs₀ hz₀
    (by rw [hP]; exact hb) hc


end PhaseTwo.Rep
