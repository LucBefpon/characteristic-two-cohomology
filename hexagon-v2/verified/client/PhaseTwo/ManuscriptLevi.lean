import PhaseTwo.ABComplementFiltrations
import PhaseTwo.CommExtension
import PhaseTwo.RepLevi

/-!
# Recognizing the Levi in Theorems A and B

A geometric Levi presented as a scheme complement needs no separate
reductivity hypothesis. First construct a reductive model for the
centralizer of an arbitrary torus. Then the limit in the parabolic and
unique lift from the fixed group are inverse group scheme morphisms.
Testing the complement on all coefficient algebras is essential here.
-/
namespace PhaseTwo.Manuscript
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.Lattice CharTwo.AstraSprint.Levi
open PhaseTwo.ABComplement PhaseTwo.Rep
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {G : AffineGroup K A} {L : AffineGroup K B} {M : AffineGroup K C}
    {ι : L.Hom G} {j : M.Hom G} {ρ : (splitTorus K 1).Hom G}
    {r s : ℕ}

/-- The two maps are constructed from limits at the universal points.
Their group laws hold on arbitrary coefficient algebras. -/
theorem complement_iso (h : SchemeComplement ρ ι) (c : ABReview.IsCentralizer j ρ) :
    Nonempty (M.Isomorphism L) := by
  obtain ⟨m,hm⟩ := (h C).lift ((c.image (j.point M.generic)).mp ⟨_,rfl⟩)
  have step {R : Type} [CommRing R] [Algebra K R] (x : M.Point R) :
      LimitOver ρ (ι.point (⟨x.eval.comp m.eval⟩ : L.Point R)) (j.point x) :=
    hm.extend x.eval
  let f : M.Hom L := {
    pull := m.eval
    product := by
      intro R _ _ x y
      apply (h R).unique (step (x*y))
      rw [map_mul, map_mul]
      exact (step x).mul (step y) }
  obtain ⟨w,hw⟩ := (h B).range L.generic
  obtain ⟨n,rfl⟩ := (c.image w).mpr hw.fixed
  have back {R : Type} [CommRing R] [Algebra K R] (x : L.Point R) :
      LimitOver ρ (ι.point x) (j.point (⟨x.eval.comp n.eval⟩ : M.Point R)) :=
    hw.extend x.eval
  let g : L.Hom M := {
    pull := n.eval
    product := by
      intro R _ _ x y
      apply c.mono
      rw [map_mul]
      apply (back (x*y)).unique
      rw [map_mul]
      exact (back x).mul (back y) }
  refine ⟨⟨f,g,Hom.generic_ext ?_,Hom.generic_ext ?_⟩⟩
  · exact c.mono ((back m).unique hm)
  · exact (h B).unique (step n) hw

section Closed
variable [IsAlgClosed K]

/-- Factor the restriction of characters through its image lattice.
Divisibility of K* makes the second map surjective on torus points. -/
theorem subtorus_range (T : G.Torus r) (S : G.Torus s) (ht : T.τ.range ≤ S.τ.range) :
    ∃ (q : ℕ) (p : Lattice s →ₗ[ℤ] Lattice q) (hp : Function.Surjective p),
      T.τ.range = (subtorus S hp).τ.range := by
  obtain ⟨a,ha,_⟩ := S.laurent_map T.τ T.regular ht
  let b := Module.finBasis ℤ (LinearMap.range a)
  let p := b.equivFun.toLinearMap.comp a.rangeRestrict
  let k := (LinearMap.range a).subtype.comp b.equivFun.symm.toLinearMap
  have hp : Function.Surjective p := b.equivFun.surjective.comp (by
    rintro ⟨_,t,rfl⟩
    exact ⟨t,rfl⟩)
  have hk : Function.Injective k := Subtype.val_injective.comp b.equivFun.symm.injective
  have kp (z) : k (p z) = a z :=
    congrArg Subtype.val (b.equivFun.symm_apply_apply (a.rangeRestrict z))
  have eq (t : TorusPoints K r) : T.τ t = (subtorus S hp).τ (pullPoints K k t) := by
    rw [ha,subtorus_at]
    apply congrArg S.τ
    funext i
    change character (a (unitVector i)) t =
      character (p (unitVector i)) (pullPoints K k t)
    rw [character_pull,kp]
  refine ⟨_,p,hp,le_antisymm ?_ ?_⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨_,(eq t).symm⟩
  rintro _ ⟨t,rfl⟩
  obtain ⟨u,rfl⟩ := pull_onto K hk t
  exact ⟨u,eq u⟩

variable [CharP K 2] [Algebra.FiniteType K A]

theorem containing_torus (T : G.Torus r) :
    ∃ (s : ℕ) (S : G.Torus s), S.Maximal ∧ T.τ.range ≤ S.τ.range := by
  classical
  let := G.finite_lie
  let ranks := (Finset.range (Module.finrank K G.lie + 1)).filter
    (fun s => ∃ S : G.Torus s, T.τ.range ≤ S.τ.range)
  have mem {s : ℕ} (S : G.Torus s) (hs : T.τ.range ≤ S.τ.range) : s ∈ ranks := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_),S,hs⟩
    rw [← S.lie_rank]
    exact Submodule.finrank_le _
  have hn : ranks.Nonempty := ⟨r,mem T le_rfl⟩
  obtain ⟨S,hS⟩ := (Finset.mem_filter.mp (ranks.max'_mem hn)).2
  refine ⟨_,S,?_,hS⟩
  intro t U hu
  exact Torus.range_eq_of_rank hu (Finset.le_max' _ _ (mem U (hS.trans hu)))

theorem torus_model (red : G.Reductive) (T : G.Torus r) :
    (Hull.scheme (T.central ⊤)).Reductive ∧
    ABReview.IsCentralizer (Hull.incl (T.central ⊤)) (Hull.incl T.τ.range) := by
  obtain ⟨s,S,hm,hs⟩ := containing_torus T
  obtain ⟨q,p,hp,he⟩ := subtorus_range T S hs
  obtain ⟨P,Q,hP,hQ,hPQ⟩ := S.opposite_pair (S.structureCriteria red hm) red
  let F : G.Flag := ⟨s,S,hm,P,Q,hP,hQ,hPQ⟩
  obtain ⟨d⟩ := F.data_exists red
  have hc : T.central ⊤ = (subtorus S hp).central ⊤ := by
    rw [Torus.central_top,Torus.central_top,he]
  have hred : (Hull.scheme (T.central ⊤)).Reductive := by
    rw [hc]
    exact central_reductive red d hp
  exact ⟨hred,scheme_centralizer hred red (Hull.onto _)
    ((Hull.embed_range _).trans (Hull.eq _ (central_closed T)))⟩

theorem torus_reductive (red : G.Reductive) (T : G.Torus r)
    (h : ABReview.IsCentralizer ι (Hull.incl T.τ.range)) : L.Reductive := by
  obtain ⟨hr,hc⟩ := torus_model red T
  obtain ⟨f,g,_,_,hl,hr'⟩ := hc.closed.unique_of_range h.closed (by
    intro R _ _
    exact Subgroup.ext fun x => (hc.image x).trans (h.image x).symm)
  let := h.closed.finite_type
  exact Commutator.reductive_iso ⟨f,g,hl,hr'⟩ hr

theorem complement_reductive [Algebra.FiniteType K B] (red : G.Reductive)
    (h : SchemeComplement ρ ι) : L.Reductive := by
  obtain ⟨_,T,η,rfl⟩ := cocharacter ρ
  obtain ⟨s,D,hD⟩ := ground_torus T η
  obtain ⟨hr,hc⟩ := torus_model red D
  have hd : ABReview.IsCentralizer (Hull.incl (D.central ⊤)) (ray T η) := by
    constructor
    · intro R _ _
      exact hc.mono
    intro R _ _ x
    rw [hc.image,torus_scheme_test,hD,centralizes_ray]
  obtain ⟨e⟩ := complement_iso h hd
  exact Commutator.reductive_iso e hr

end Closed

variable [CharP K 2] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

/-- A geometric scheme complement gives both hypotheses of the older
Levi interface. No cocharacter over the original field is required. -/
theorem geometric_levi (red : G.Reductive) :
    Geometric ι ↔ L.Reductive ∧ IsLevi (ι.scalarExtension (AlgebraicClosure K)) := by
  constructor
  · rintro ⟨μ,h⟩
    have hL := complement_reductive (red.extendField _) h
    exact ⟨Reductive.descend hL,SchemeComplement.levi h hL⟩
  rintro ⟨redL,h⟩
  exact (geometric_iff redL red).mpr h

theorem geometric_torus (red : G.Reductive) :
    Geometric ι ↔ ∃ (s : ℕ) (T : (G.extendField (AlgebraicClosure K)).Torus s),
      ABReview.IsCentralizer (ι.scalarExtension (AlgebraicClosure K)) (Hull.incl T.τ.range) := by
  constructor
  · intro h
    exact (geometric_iff_torus ((geometric_levi red).mp h).1 red).mp h
  rintro ⟨s,T,h⟩
  have hL : L.Reductive := Reductive.descend (torus_reductive (red.extendField _) T h)
  exact (geometric_iff_torus hL red).mpr ⟨s,T,h⟩

end
end PhaseTwo.Manuscript
