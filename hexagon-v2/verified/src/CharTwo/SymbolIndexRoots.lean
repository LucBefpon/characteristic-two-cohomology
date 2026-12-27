import CharTwo.SymbolIndexFlags
import CharTwo.SymbolIndexSimple
import CharTwo.SymbolIndexLattices

/-!
# Recovery of the positive and negative root systems

We compare the indexing choices with the entire nonzero adjoint
support, the two unipotent radicals, and the simple coroot test.
The element acting on the character lattice is characterized by
reversing the signs of all positive roots.
-/

namespace CharTwo.AffineGroup.Flag
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {n : G.Point K} {w : F.P ≃ₗ[ℤ] F.P}

theorem Implements.inv_equiv (h : F.Implements n w.toLinearMap) :
    F.Implements n⁻¹ w.symm.toLinearMap := by
  intro t
  let u := pullPoints K w.symm.toLinearMap t
  obtain ⟨v,hv,he⟩ := h u
  have ht : v = t := by
    apply Lattice.character_separates_points
    intro a
    rw [← he]
    exact (character_pull _ _ _).trans (congrArg (fun b => character b t) (w.symm_apply_apply a))
  refine ⟨u,?_,fun i => (character_pull _ t i).symm⟩
  rw [← ht,← hv,inv_inv,← mul_assoc n,mul_inv_cancel_left,mul_inv_cancel_right]

namespace Data
variable {d : F.Data} {a : F.P}

theorem RootSupport.signed_iff (h : d.RootSupport) :
    a ∈ d.signedRoots ↔ a ≠ 0 ∧ ∃ v : G.lie, v ≠ 0 ∧ F.T.Weight a v :=
  ⟨fun ha => ⟨d.signedRoot_ne ⟨a,ha⟩,d.signedRoot_exists ⟨a,ha⟩⟩,
    fun ⟨hn,_,hv,hw⟩ => (d.mem_signedRoots _).mpr (h a hn _ hv hw)⟩

theorem RootSupport.positive_iff [Infinite K] (h : d.RootSupport) :
    a ∈ d.roots ↔ a ∈ d.signedRoots ∧ 0 < d.height a := by
  refine ⟨fun ha => ⟨(d.mem_signedRoots a).mpr (.inl ha),h.positive _ ha⟩,fun ⟨ha,hp⟩ => ?_⟩
  refine ((d.mem_signedRoots a).mp ha).resolve_right (fun hm => ?_)
  have hn := h.positive _ hm
  rw [height,neg_pair] at hn
  rw [height] at hp
  omega

variable [IsAlgClosed K] [CharP K 2] [Algebra.FiniteType K A]
    (d) (red : G.Reductive)

section
include red

theorem signed_roots (a : F.P) :
    a ∈ d.signedRoots ↔ a ≠ 0 ∧ ∃ v : G.lie, v ≠ 0 ∧ F.T.Weight a v :=
  (d.index_geometry red).1.signed_iff

theorem positive_roots (a : F.P) :
    a ∈ d.roots ↔ a ≠ 0 ∧ ∃ v ∈ subgroupLie (F.T.rising d.twiceRho),
      v ≠ 0 ∧ F.T.Weight a v := by
  constructor
  · intro ha
    let := red.domain
    obtain ⟨rank,hr⟩ := root_structure K G red F d
    let q := (rank.rootGroups hr).root a ha
    refine ⟨((d.positive _).mp ha).1,q.plus.vector,q.plus.vector_in ?_,
      (rank.spaces hr).plus_nonzero ha,q.plus.vector_weight⟩
    intro x
    exact (q.plus.contracted _ (rank.support.positive a ha) x).rising
  · rintro ⟨hn,v,hv,hne,hw⟩
    apply (d.positive a).mpr
    refine ⟨hn,v,?_,hne,hw⟩
    intro z hz
    exact hv z (fun g hg => hz g (by rw [(d.halves red).1]; exact F.T.rising_half _ hg))

theorem negative_roots (a : F.P) :
    -a ∈ d.roots ↔ a ≠ 0 ∧ ∃ v ∈ subgroupLie F.minus, v ≠ 0 ∧ F.T.Weight a v := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have h : p.RootSpaces := rank.spaces hr
  let q : d.RootFrame := ⟨p.root,h.support,h.plus⟩
  constructor
  · intro ha
    let r := p.root (-a) ha
    refine ⟨neg_ne_zero.mp ((d.positive _).mp ha).1,r.minus.vector,
      r.minus.vector_in (fun x => (r.negative x).1),h.minus_nonzero ha,?_⟩
    simpa only [neg_neg] using r.minus.vector_weight
  · rintro ⟨hn,v,hv,hne,hw⟩
    exact q.minus_root hv hne hn hw

theorem dominant_iff_simple (x : F.P) :
    d.Dominant x ↔ ∀ b ∈ simpleRoots d.roots, 0 ≤ Lattice.pair x (d.coroot b) :=
  (d.index_geometry red).1.positive.dominant_simple x

theorem simple_height (ha : a ∈ simpleRoots d.roots) : d.height a = 2 := by
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  exact rank.support.height_simple hr ha

end

variable {d} {p : d.RootGroups}

omit [IsAlgClosed K] [Algebra.FiniteType K A] in
theorem RootGroups.RootSpaces.turn_forward [Infinite K] (h : p.RootSpaces)
    (hn : F.Implements n w.toLinearMap) (hs : ∀ a ∈ d.roots, -w a ∈ d.roots)
    {g : G.Point K} (hg : g ∈ F.Uminus) : n*g*n⁻¹ ∈ F.U := by
  let M := F.plus.toSubmonoid.comap (MulAut.conj n).toMonoidHom
  have hm : g ∈ M := by
    refine (Submonoid.closure_le.mpr ?_ : _ ≤ M) (p.lower hg)
    rintro _ ⟨a,ha,x,rfl⟩
    change n * (p.root a ha).minus.u x * n⁻¹ ∈ F.plus
    let q := (p.root a ha).minus
    have hp : 0 < d.height (w (-a)) := by rw [map_neg]; exact h.support.positive _ (hs _ ha)
    have hz : w (-a) ≠ 0 := fun e => by rw [e,d.height_zero] at hp; exact lt_irrefl _ hp
    have he := (q.moved_scaled _ hn).into F.plus h.support hz (by
      intro j hj
      apply h.positive_generated
      change 0 < Lattice.pair _ d.twiceRho
      rw [smul_pair]
      exact mul_pos (by omega) hp) x
    rwa [q.moved_at] at he
  change n*g*n⁻¹ ∈ F.plus at hm
  simpa only [inv_inv] using unipotents_conj (t := n⁻¹) (C := F.plus) hg
    (by simpa only [inv_inv] using hm)

include red in
theorem longest_iff_signs (d : F.Data) (w : F.P ≃ₗ[ℤ] F.P) :
    F.Longest w ↔ w.toLinearMap ∈ F.normalizerMaps ∧ ∀ a ∈ d.roots, -w a ∈ d.roots := by
  let := red.domain
  obtain ⟨rank,hr⟩ := root_structure K G red F d
  let p := rank.rootGroups hr
  have h : p.RootSpaces := rank.spaces hr
  constructor
  · intro hw
    rw [Longest.unique red hw d.longest]
    exact ⟨d.longest_normalizes,h.opposition rank.central⟩
  rintro ⟨⟨n,hn⟩,hs⟩
  obtain ⟨z,hu,hz⟩ := d.longest
  have hi : F.Implements n w.toLinearMap := hn
  have ht : F.Implements (z*n⁻¹) (d.w₀.toLinearMap * w.symm.toLinearMap) :=
    Implements.mul hz hi.inv_equiv
  have hm : ∀ u ∈ F.U, (z*n⁻¹)⁻¹*u*(z*n⁻¹) ∈ F.U := by
    intro u h'
    have he := h.turn_forward hi hs (unipotents_conj h' ((hu u).mp h'.1))
    rw [mul_inv_rev,inv_inv]
    simpa only [mul_assoc] using he
  have hj : Function.Injective (d.w₀.toLinearMap * w.symm.toLinearMap) :=
    fun _ _ he => w.symm.injective (d.w₀.injective he)
  have hw : d.w₀ = w := by
    apply LinearEquiv.ext
    intro x
    have he := ht.fixes_all hj (h.dense_product rank.central) (p.contracts h.support.positive) hm (w x)
    change d.w₀ (w.symm (w x)) = w x at he
    rwa [w.symm_apply_apply] at he
  exact hw ▸ d.longest

end Data
end
end CharTwo.AffineGroup.Flag
