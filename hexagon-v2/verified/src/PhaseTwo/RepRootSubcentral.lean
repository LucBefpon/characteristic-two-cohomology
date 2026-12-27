import PhaseTwo.RepRootTorus

/-!
# Square-zero points of the full transverse centralizer lie in the flat space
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


include hp h

omit [Algebra.FiniteType K A] in
theorem flat_subcentral : d.flatSpace a ≤ subgroupLie Jₐ := by
  apply flat_le
  intro b w hw
  rcases hw.source with hb|⟨_,hm⟩
  · have hk := (hp b).mpr hw.perp
    rcases (d.mem_signedRoots _).mp hb with hb|hb
    · obtain ⟨k,he⟩ := h.plus _ hb _ hw.weight
      rw [he]
      exact Submodule.smul_mem _ _
        ((p.root b hb).plus.vector_in (line_subcentral hs hk (p.root b hb).plus))
    obtain ⟨k,he⟩ := h.minus _ hb _ (show F.T.Weight (- -b) w by rw [neg_neg];exact hw.weight)
    rw [he]
    exact Submodule.smul_mem _ _
      ((p.root _ hb).minus.vector_in (line_subcentral hs (by rw [neg_neg,hk]) _))
  exact Hull.lie_le (torus_subcentral F.T hs) hm.1

theorem subcentral_remaining (hu : u ∈ subgroupLie Jₐ) :
    u - d.weightProj 0 u ∈ d.perpSpace a := by
  apply d.weightProj_induction
  intro b
  rw [map_sub]
  by_cases hb : b = 0
  · rw [hb,d.weightProj_same (d.weightProj_weight 0 u),sub_self]
    exact Submodule.zero_mem _
  rw [d.weightProj_other hb (d.weightProj_weight 0 u),sub_zero]
  by_cases hn : d.weightProj b u = 0
  · rw [hn]
    exact Submodule.zero_mem _
  have hw := d.weightProj_weight b u
  apply perpSpace_mem ((d.mem_signedRoots _).mpr (h.support _ hb _ hn hw)) _ hw
  apply (hp b).mp
  by_contra hz
  obtain ⟨z,hz'⟩ := Lattice.separate (K := K) hz
  have he := congrArg (d.weightProj b) (central_ad (Sₐ) hu z)
  rw [subtorus_at,d.weightProj_torus,hw,character_pull] at he
  apply hz'
  rw [character_zero]
  exact Units.ext (smul_left_injective K hn (he.trans (one_smul K _).symm))

include g ht in
theorem subcentral_null_flat (hu : u ∈ subgroupLie Jₐ) (h₀ : G.rsq u = 0) :
    u ∈ d.flatSpace a := by
  let t := d.weightProj 0 u
  have ht' : t ∈ subgroupLie F.T.τ.range := ht t (d.weightProj_weight _ _)
  have hr : u - t ∈ d.flatSpace a := Submodule.mem_sup_right (subcentral_remaining h hs hp hu)
  have hh : G.model.ad Fₐ (u - t) = 0 := g.flat_killed h hr
  have he : G.model.ad u Fₐ = F.T.dChar (-a) t • Fₐ := by
    rw [map_sub,sub_eq_zero] at hh
    rw [G.model.ad_symm,hh,G.model.ad_symm,F.T.tangent_ad ht' (p.vectors_weight g.root)]
  have hz := G.model.ad_sq u (G.model_zero u h₀) Fₐ
  rw [he,map_smul,he,smul_smul,smul_eq_zero,or_iff_left (h.vector_ne g.root),
    mul_self_eq_zero,F.T.dChar_neg ht',neg_eq_zero] at hz
  have hm : t ∈ d.flatSpace a :=
    Submodule.mem_sup_left ⟨ht',LinearMap.mem_ker.mpr hz⟩
  exact (sub_add_cancel u t) ▸ (d.flatSpace a).add_mem hr hm


end PhaseTwo.Rep
