import PhaseTwo.RepRootChart
import PhaseTwo.RepDensity

/-!
# The part of the residual mark supported on singleton strings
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


def singlePart (d : F.Data) (a : F.P) : Submodule K G.lie :=
  Submodule.span K {v : G.lie | ∃ b ∈ d.signedRoots,
    Lattice.pair b (d.coroot a) = 0 ∧ ¬d.StringCenter a b ∧ F.T.Weight b v}

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem single_mem (hb : b ∈ d.signedRoots)
    (hp : Lattice.pair b (d.coroot a) = 0) (hc : ¬d.StringCenter a b) (hw : F.T.Weight b u) :
    u ∈ singlePart d a := Submodule.subset_span ⟨b,hb,hp,hc,hw⟩

omit [CharP K 2] [Algebra.FiniteType K A] [IsAlgClosed K] in
theorem single_torus (hu : u ∈ singlePart d a) (z : Kˣ) :
    localAd (F.T.τ (cocharacter (d.coroot a) z)) u = u := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b,_,hp,_,hw⟩ := hv
    rw [hw,character_pair,hp,zpow_zero,Units.val_one,one_smul]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add,hx,hy]
  | smul c x _ hx => rw [map_smul,hx]

include g h

theorem single_fixed (hu : u ∈ singlePart d a) :
    u ∈ rootVariable (αr) ∧ Sh u = u ∧ G.model.ad Eₐ u = 0 := by
  induction hu using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨b,hb,hp,hc,hw⟩ := hv
    have hs : d.Slice a b v := ⟨hw,hp,Or.inl hb⟩
    exact ⟨⟨hs.mem,readCoroot_nonzero (αr) (d.signedRoot_ne ⟨b,hb⟩) hw⟩,
      g.unchanged h hc hw,(G.model.ad_symm _ _).trans (g.slice_upper hs hc)⟩
  | zero => exact ⟨Submodule.zero_mem _,map_zero _,map_zero _⟩
  | add x y _ _ hx hy =>
    exact ⟨Submodule.add_mem _ hx.1 hy.1,by rw [map_add,hx.2.1,hy.2.1],
      by rw [map_add,hx.2.2,hy.2.2,add_zero]⟩
  | smul c x _ hx =>
    exact ⟨Submodule.smul_mem _ _ hx.1,by rw [map_smul,hx.2.1],
      by rw [map_smul,hx.2.2,smul_zero]⟩

theorem single_add (hu : u ∈ singlePart d a) (hu' : G.rsq u = 0) :
    G.rsq (Fₐ + u) = 0 := by
  obtain ⟨hm,he,_⟩ := single_fixed g h hu
  have h₀ := low_square g h 1 hm.1
  rwa [lowBlock,one_smul,he,hu'] at h₀

omit h in
include red in
theorem single_translate (hu : u ∈ singlePart d a) (hu' : G.rsq (Fₐ + u) = 0) (t : Kˣ) :
    ∃ l : G.Point K, localAd l (Fₐ + u) = Fₐ + (t : K) • u := by
  obtain ⟨r,hr⟩ := scalable red hu' t
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : K) (by decide : 0 < 2)
  have hz' : z ≠ 0 := fun he => t.ne_zero (by rw [← hz,he,zero_pow (by decide : 2 ≠ 0)])
  let s := Units.mk0 z hz'
  have hs : s^(2 : ℤ) = t := by rw [show (2:ℤ) = ((2:ℕ) : ℤ) from rfl,zpow_natCast]; exact Units.ext hz
  let l := F.T.τ (cocharacter (d.coroot a) s)
  refine ⟨l*r,?_⟩
  rw [localAd_mul,hr,map_smul,map_add,single_torus hu,p.vectors_weight g.root,character_pair,
    neg_pair,g.two,zpow_neg,hs,smul_add,smul_smul,← Units.val_mul,mul_inv_cancel,
    Units.val_one,one_smul]


end PhaseTwo.Rep
