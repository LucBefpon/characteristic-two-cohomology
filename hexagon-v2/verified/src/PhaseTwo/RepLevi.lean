import PhaseTwo.RepRadical

/-!
# The connected centralizer is a reductive Levi subgroup

Push a proposed normal unipotent subgroup through the closed immersion
and use the ambient torus and root parameters. Geometric reductivity
then follows from the rational radical criterion. The inherited torus
is maximal because its full point centralizer is already known in G.
-/

noncomputable section
namespace PhaseTwo.Rep

open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Extension.Rigidity

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

open CharTwo.AstraSprint.Levi

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem central_closed {r : ℕ} (T : G.Torus r) :
    G.Closed (T.central ⊤ : Set (G.Point K)) :=
  T.central_closed (fun _ hn => (hn (Subgroup.mem_top _)).elim)

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem central_isLevi {r : ℕ} (T : G.Torus r) : IsLevi (Hull.incl (T.central ⊤)) := by
  refine ⟨Hull.onto _,r,T,?_⟩
  exact (Hull.embed_range _).trans (Hull.eq _ (central_closed T))

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem image_normal {H : Subgroup (G.Point K)}
    {U : Subgroup ((Hull.scheme H).Point K)} (hn : U.Normal) :
    Hull.Normalizes H (U.map (Hull.embed H)) := by
  intro x hx
  have h : x ∈ (Hull.embed H).range := by rw [Hull.embed_range]; exact Hull.le H hx
  obtain ⟨g,rfl⟩ := h
  rintro _ ⟨y,hy,rfl⟩
  exact ⟨_,hn.conj_mem _ hy g,by rw [map_mul,map_mul,map_inv]⟩

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem image_unipotent {H : Subgroup (G.Point K)}
    {U : Subgroup ((Hull.scheme H).Point K)} (hu : (Hull.scheme H).Unipotent U) :
    G.Unipotent (U.map (Hull.embed H)) := by
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨n,he⟩ := hu _ hx
  exact ⟨n,by rw [← map_pow,he,map_one]⟩

theorem central_reductive (red : G.Reductive) (d : F.Data)
    {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s} (hs : Function.Surjective π) :
    (Hull.scheme ((subtorus F.T hs).central ⊤)).Reductive := by
  let T := subtorus F.T hs
  let H := T.central ⊤
  let L := Hull.scheme H
  have hH := central_closed T
  let := Hull.domain H (T.central_connected ⊤)
  have hr : Hull.RationalRadical L := by
    intro U hn hj hc hu
    let N := U.map (Hull.embed H)
    have hN : N ≤ H := by
      rw [← show (Hull.embed H).range = H from (Hull.embed_range H).trans (Hull.eq H hH)]
      rintro _ ⟨g,_,rfl⟩
      exact ⟨g,rfl⟩
    have hN' := central_no_radical red d hs hN (image_normal hn)
      ((Hull.image_connected H _).mpr hc) (Hull.image_closed H hj) (image_unipotent hu)
    apply (Subgroup.eq_bot_iff_forall _).mpr
    intro x hx
    apply Hull.point_inj H
    rw [map_one]
    exact (Subgroup.eq_bot_iff_forall _).mp hN' _ ⟨x,hx,rfl⟩
  have hc := L.separating_of_reduced.geometric
  exact ⟨L.smooth_of_domain,hc,hr.geometric (hc K)⟩

theorem inherited_maximal (red : G.Reductive) (d : F.Data) {H : Subgroup (G.Point K)}
    (ht : F.T.τ.range ≤ H) : (Hull.torus H F.T ht).Maximal := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  let T := Hull.torus H F.T ht
  intro s Q hq
  apply le_antisymm _ hq
  rw [Hull.torus_range]
  rintro _ ⟨u,rfl⟩
  change Hull.embed H (Q.τ u) ∈ F.T.τ.range
  apply fixed_regular red F.T rank.central (regular_line rank.support)
  intro t
  obtain ⟨v,hv⟩ := hq (show T.τ t ∈ T.τ.range from ⟨t,rfl⟩)
  change Hull.embed H (Q.τ u) * Hull.embed H (T.τ t) =
    Hull.embed H (T.τ t) * Hull.embed H (Q.τ u)
  rw [← hv,← map_mul (Hull.embed H),← map_mul (Hull.embed H),← map_mul,mul_comm,map_mul]

end PhaseTwo.Rep
