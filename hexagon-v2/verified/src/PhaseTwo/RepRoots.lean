import PhaseTwo.RepLevi

/-!
# Exact root support of the connected centralizer

On the common torus the nonzero weights in the Levi Lie algebra are
precisely the ambient signed roots annihilating the subtorus. One
inclusion uses the centralizer equation, the other the rank-one paths.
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

variable {s : ℕ} {π : F.P →ₗ[ℤ] CharTwo.Lattice s}

theorem inherited_regular (red : G.Reductive) (d : F.Data)
    {H : Subgroup (G.Point K)} (ht : F.T.τ.range ≤ H) :
    (Hull.torus H F.T ht).RegularLine d.twiceRho := by
  obtain ⟨rank,_⟩ := root_structure K G red F d
  intro i hi v hv hw
  have hn : (Hull.incl H).tangent v ≠ 0 :=
    fun h => hv ((Hull.incl H).inj_tangent (Hull.onto H) (h.trans (map_zero _).symm))
  exact regular_line rank.support _ hi _ hn ((Hull.torus_weight H _ ht).mp hw)

theorem subcentral_weights (red : G.Reductive) (d : F.Data) (hs : Function.Surjective π)
    (a : F.P) :
    let H := (subtorus F.T hs).central ⊤
    let T := Hull.torus H F.T (torus_subcentral F.T hs)
    (a ≠ 0 ∧ ∃ v : (Hull.scheme H).lie, v ≠ 0 ∧ T.Weight a v) ↔
      a ∈ d.signedRoots ∧ π a = 0 := by
  let := red.domain
  intro H T
  let ht : F.T.τ.range ≤ H := torus_subcentral F.T hs
  obtain ⟨rank,hd⟩ := root_structure K G red F d
  let p := rank.rootGroups hd
  have hp : p.RootSpaces := rank.spaces hd
  constructor
  · rintro ⟨ha,v,hv,hw⟩
    have hw' := (Hull.torus_weight H F.T ht).mp hw
    have hn : (Hull.incl H).tangent v ≠ 0 :=
      fun h => hv ((Hull.incl H).inj_tangent (Hull.onto H) (h.trans (map_zero _).symm))
    exact ⟨(d.signed_roots red _).mpr ⟨ha,_,hn,hw'⟩,
      subcentral_weight F.T hs ((Hull.tangent H).le ⟨v,rfl⟩) hw' hn⟩
  rintro ⟨ha,hπ⟩
  refine ⟨((d.signed_roots red _).mp ha).1,?_⟩
  have aux {b : F.P} (hb : π b = 0) (q : F.Parameter b) (hne : q.vector ≠ 0) :
      ∃ v : (Hull.scheme H).lie, v ≠ 0 ∧ T.Weight b v := by
    have hq : q.vector ∈ subgroupLie H := q.vector_in (line_subcentral hs hb q)
    obtain ⟨v,hv⟩ := (Hull.tangent H).ge hq
    refine ⟨v,fun h => hne ?_,(Hull.torus_weight H F.T ht).mpr ?_⟩
    · rw [← hv,h,map_zero]
    rw [hv]
    exact q.vector_weight
  rcases (d.mem_signedRoots _).mp ha with h|h
  · exact aux hπ (p.root a h).plus (hp.plus_nonzero h)
  have h' := aux (show π (- -a) = 0 by rw [neg_neg,hπ])
    (p.root (-a) h).minus (hp.minus_nonzero h)
  rwa [neg_neg] at h'

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem negated_iff {μ : F.Y} {w : F.P ≃ₗ[ℤ] F.P} (hw : Preserves w μ)
    (ho : OppositeOn d μ w) {a : F.P} (ha : a ∈ d.signedRoots) :
    w a = -a ↔ Lattice.pair a μ = 0 := by
  refine ⟨fun he => ?_,ho _ ha⟩
  have h := hw a
  rw [he,neg_pair] at h
  omega

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem inherited_implementation {H : Subgroup (G.Point K)} (ht : F.T.τ.range ≤ H)
    {n : G.Point K} (hn : n ∈ H) {w : F.P ≃ₗ[ℤ] F.P} (hw : F.Implements n w.toLinearMap) :
    let T := Hull.torus H F.T ht
    ∀ t, ∃ u, (Hull.member H hn)⁻¹ * T.τ t * Hull.member H hn = T.τ u ∧
      ∀ a, character (w a) t = character a u := by
  intro T t
  obtain ⟨u,he,hu⟩ := hw t
  refine ⟨u,?_,hu⟩
  apply Hull.point_inj H
  rw [map_mul,map_mul,map_inv,Hull.incl_member]
  exact he

end PhaseTwo.Rep
