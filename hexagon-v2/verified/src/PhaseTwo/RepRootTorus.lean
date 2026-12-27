import PhaseTwo.RepRootSlice
import PhaseTwo.RepSubtorus

/-!
# The central torus and the coroot direction on Lie algebras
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


omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem subtorus_lie : subgroupLie (Sₐ).τ.range ≤ subgroupLie F.T.τ.range := by
  apply Hull.lie_le
  rintro _ ⟨v,rfl⟩
  rw [subtorus_at]
  exact ⟨_,rfl⟩

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem subtorus_char (hu : u ∈ subgroupLie (Sₐ).τ.range) (b : F.P) :
    (Sₐ).dChar (π b) u = F.T.dChar b u := by
  apply (Sₐ).dChar_eq hu (z := F.T.charLift b)
  intro z
  rw [subtorus_at,F.T.charLift_eval,character_pull]

include hp

omit [Algebra.FiniteType K A] [CharP K 2] [IsAlgClosed K] in
theorem subtorus_char_eq (hu : u ∈ subgroupLie (Sₐ).τ.range)
    (he : Lattice.pair b (d.coroot a) = Lattice.pair c (d.coroot a)) :
    F.T.dChar b u = F.T.dChar c u := by
  have he' : π b = π c := by
    rw [← sub_eq_zero,← map_sub,hp,sub_pair,he,sub_self]
  rw [← subtorus_char hs hu,← subtorus_char hs hu,he']

omit [Algebra.FiniteType K A] in
theorem subtorus_coroot (r : d.Root a) : r.corootTangent ∈ subgroupLie (Sₐ).τ.range := by
  choose j hj using fun z => hs z
  have h₁ (b c : F.P) (h : π b = π c) :
      Lattice.pair b (d.coroot a) = Lattice.pair c (d.coroot a) := by
    rw [← sub_eq_zero,← sub_pair,← hp,map_sub,h,sub_self]
  let f : CharTwo.Lattice s →+ K := {
    toFun z := (Lattice.pair (j z) (d.coroot a) : K)
    map_zero' := by
      rw [(hp _).mp (hj 0),Int.cast_zero]
    map_add' v w := by
      rw [h₁ (j (v+w)) (j v+j w) (by rw [hj,map_add,hj,hj]),add_pair,Int.cast_add] }
  obtain ⟨z,hz,hf⟩ := (Sₐ).realizes_tangent f
  have h : r.corootTangent = z := by
    apply sub_eq_zero.mp
    apply F.T.dChar_detect (Submodule.sub_mem _ r.coroot_mem (subtorus_lie hs hz))
    intro b
    rw [map_sub,r.coroot_pair,← subtorus_char hs hz,hf]
    change (Lattice.pair b (d.coroot a) : K) -
      (Lattice.pair (j (π b)) (d.coroot a) : K) = 0
    rw [h₁ _ _ (hj _),sub_self]
  rwa [h]


include g h in
theorem subtorus_inter (hu : u ∈ subgroupLie (Sₐ).τ.range) (hf : u ∈ d.flatSpace a) :
    u ∈ K ∙ Hₐ := by
  have ht := subtorus_lie hs hu
  have hz : F.T.differentialAt u ht a = 0 :=
    (h.toral_kernel g.root ht).mp (g.flat_killed h hf)
  by_cases hex : ∃ b, Lattice.pair b (d.coroot a) = 1
  · obtain ⟨b,hb⟩ := hex
    refine Submodule.mem_span_singleton.mpr ⟨F.T.dChar b u,sub_eq_zero.mp ?_⟩
    apply F.T.dChar_detect (Submodule.sub_mem _
      (Submodule.smul_mem _ _ (Root.coroot_mem (αr))) ht)
    intro c
    have he := subtorus_char_eq hs hp hu (b := Lattice.pair c (d.coroot a) • b)
      (c := c) (by rw [smul_pair,hb,mul_one])
    change F.T.differentialAt u ht (Lattice.pair c (d.coroot a) • b) = F.T.dChar c u at he
    rw [map_zsmul,zsmul_eq_mul] at he
    rw [map_sub,map_smul,Root.coroot_pair,smul_eq_mul,mul_comm,sub_eq_zero]
    exact he
  have he (c : F.P) : Lattice.pair c (d.coroot a) % 2 = 0 := by
    by_contra hn
    apply hex
    refine ⟨c - (Lattice.pair c (d.coroot a)/2) • a,?_⟩
    rw [sub_pair,smul_pair,g.two]
    omega
  have h₀ : u = 0 := by
    apply F.T.dChar_detect ht
    intro c
    let m := Lattice.pair c (d.coroot a)/2
    have hq := subtorus_char_eq hs hp hu (b := c) (c := m • a) (by
      rw [smul_pair,g.two]
      unfold m
      have := he c
      omega)
    rw [hq]
    change F.T.differentialAt u ht (m • a) = 0
    rw [map_zsmul,hz,smul_zero]
  rw [h₀]
  exact Submodule.zero_mem _

end PhaseTwo.Rep
