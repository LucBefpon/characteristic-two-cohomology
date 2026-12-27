import PhaseTwo.RepRootUpper

/-!
# The subgroup preserving both middle-line operations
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

structure SliceMoves (l : G.Point K) : Prop where
  central : l ∈ Jₐ
  lower : localAd l Fₐ = Fₐ
  upper : localAd l Eₐ = Eₐ
  shift : ∀ y ∈ subgroupLie Jₐ, G.rsq y = 0 → Sh (localAd l y) = localAd l (Sh y)
  peak : ∀ y ∈ subgroupLie Jₐ, G.rsq y = 0 → Up (localAd l y) = localAd l (Up y)

theorem SliceMoves.mul (hl : SliceMoves g h hs l) (hm : SliceMoves g h hs m) :
    SliceMoves g h hs (l*m) := by
  refine ⟨(Jₐ).mul_mem hl.central hm.central,by rw [localAd_mul,hm.lower,hl.lower],
    by rw [localAd_mul,hm.upper,hl.upper],?_,?_⟩
  · intro y hy hy'
    rw [localAd_mul,localAd_mul,hl.shift _ (subgroupLie_ad hy hm.central)
      (by rw [localAd_sq,hy',map_zero]),hm.shift _ hy hy']
  intro y hy hy'
  rw [localAd_mul,localAd_mul,hl.peak _ (subgroupLie_ad hy hm.central)
    (by rw [localAd_sq,hy',map_zero]),hm.peak _ hy hy']

theorem SliceMoves.inv (hl : SliceMoves g h hs l) :
    SliceMoves g h hs l⁻¹ := by
  have hm := (Jₐ).inv_mem hl.central
  have he (L : G.lie →ₗ[K] G.lie)
      (hL : ∀ y ∈ subgroupLie Jₐ, G.rsq y = 0 → L (localAd l y) = localAd l (L y))
      (y : G.lie) (hy : y ∈ subgroupLie Jₐ) (hy' : G.rsq y = 0) :
      L (localAd l⁻¹ y) = localAd l⁻¹ (L y) := by
    apply (localAdEquiv l).injective
    change localAd l _ = localAd l _
    rw [← hL _ (subgroupLie_ad hy hm) (by rw [localAd_sq,hy',map_zero]),
      ← localAd_mul,← localAd_mul,mul_inv_cancel,localAd_one,localAd_one]
  have h₀ {x : G.lie} (hx : localAd l x = x) : localAd l⁻¹ x = x := by
    calc
      _ = localAd l⁻¹ (localAd l x) := congrArg _ hx.symm
      _ = x := by rw [← localAd_mul,inv_mul_cancel,localAd_one]
  exact ⟨hm,h₀ hl.lower,h₀ hl.upper,he _ hl.shift,he _ hl.peak⟩

def sliceGroup : Subgroup (G.Point K) where
  carrier := {l | SliceMoves g h hs l}
  one_mem' := ⟨(Jₐ).one_mem,localAd_one _,localAd_one _,
    fun _ _ _ => by rw [localAd_one,localAd_one],fun _ _ _ => by rw [localAd_one,localAd_one]⟩
  mul_mem' := SliceMoves.mul g h hs
  inv_mem' := SliceMoves.inv g h hs

include ht hp in
theorem single_moves (q : F.Parameter c) (hc : c ∈ d.roots)
    (hq : Lattice.pair c (d.coroot a) = 0) (h₀ : ¬d.StringCenter a c)
    (z : K) : q.u z ∈ sliceGroup g h hs :=
  ⟨line_subcentral hs ((hp _).mpr hq) q z,single_param_F g q hc hq h₀ z,
    single_param_E g q hc hq h₀ z,fun _ hy hy' =>
      single_param_shift g h q hc hq h₀ (subcentral_null_flat g h ht hs hp hy hy') z,
    fun _ hy hy' => single_param_up g h q hc hq h₀ (subcentral_null_flat g h ht hs hp hy hy') z⟩

theorem SliceMoves.coroot (hl : SliceMoves g h hs l) : localAd l Hₐ = Hₐ := by
  have he : G.model.ad Fₐ Eₐ = Hₐ := by
    rw [p.vectors_eq g.root,Root.coroot_bracket _ g.root]
  rw [← he,← localAd_ad,hl.lower,hl.upper]


end PhaseTwo.Rep
