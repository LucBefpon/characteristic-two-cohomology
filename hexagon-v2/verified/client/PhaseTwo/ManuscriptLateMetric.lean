import PhaseTwo.ManuscriptLateString
import PhaseTwo.ManuscriptLateInvariant
import PhaseTwo.ManuscriptLateQuadratic
import PhaseTwo.ManuscriptLateCenter
import PhaseTwo.SpanPacket

/-! # Theorem 12.6, the invariant quadratic obstruction

The polarization is already group invariant. Consequently checking
the quadratic itself reduces to single weight vectors. The resulting
invariant vanishes on every cascade representative, hence on the
restricted nullcone. Its polar form is nonzero on the torus.
-/
namespace PhaseTwo.ManuscriptLate.Metric
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open PhaseTwo.ManuscriptLate.SymplecticBlocks
open CharTwo.Symbol CharTwo.Lattice CharTwo.PhaseTwo.AC
open CharTwo.Extension.WeylInvolutions CharTwo.Extension.Rigidity
open CharTwo.Extension.FixedVector CharTwo.Extension.FixedVectorOrbit PhaseTwo.Span
set_option autoImplicit false
set_option maxHeartbeats 950000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {a b : F.P} {x y : G.lie}

namespace Frame
variable (M : Frame d)

theorem D_preserved (g : G.Point K)
    (h : ∀ {a : F.P} {x : G.lie}, F.T.Weight a x →
      M.D (localAd g x) (localAd g x) = M.D x x)
    (x : G.lie) : M.D (localAd g x) (localAd g x) = M.D x x := by
  let δ : G.lie →+ K :=
    { toFun := fun y => M.D (localAd g y) (localAd g y) - M.D y y
      map_zero' := by rw [map_zero,sub_self]
      map_add' := by
        intro y z
        rw [map_add,diagonal_add,diagonal_add,
          ← show M.B = cross M.D from rfl,M.B_ad]
        abel }
  apply sub_eq_zero.mp
  change δ x = 0
  rw [← d.adSplit.sum_proj x,map_sum]
  exact Finset.sum_eq_zero fun a _ => sub_eq_zero.mpr (h (d.weightProj_weight a x))

theorem D_torus_ad (t : TorusPoints K F.rank) (x : G.lie) :
    M.D (localAd (F.T.τ t) x) (localAd (F.T.τ t) x) = M.D x x := by
  apply M.D_preserved
  intro a y hy
  rw [hy t]
  by_cases ha : a = 0
  · rw [ha,character_zero,Units.val_one,one_smul]
  rw [diagonal_smul,M.D_weight ha hy,mul_zero]

theorem D_parameter (ha : a ∈ d.signedRoots) (q : F.Parameter a) (hq : q.vector ≠ 0)
    (hy : F.T.Weight (-a) y) (hyn : y ≠ 0)
    (h2 : q.term y 2 = q.vector)
    (he : M.B y q.vector = M.D (G.model.ad y q.vector) (G.model.ad y q.vector))
    (u : K) (x : G.lie) : M.D (localAd (q.u u) x) (localAd (q.u u) x) = M.D x x := by
  apply M.D_preserved
  intro b z hz
  by_cases hb : b = -a
  · subst b
    have hn : -a ≠ 0 := by
      rcases (d.mem_signedRoots a).mp ha with hp|hr
      · exact neg_ne_zero.mpr ((d.positive _).mp hp).1
      exact ((d.positive _).mp hr).1
    obtain ⟨v,rfl⟩ := M.rank.spans hn hy hyn hz
    rw [map_smul,diagonal_smul,diagonal_smul,M.D_opposite ha q hy h2 he]
  exact M.D_string ha q hq hz hb u

theorem D_simple_ad (i : Node d) (u : K) (x : G.lie) :
    M.D (localAd ((rootAt M.p i).plus.u u) x) (localAd ((rootAt M.p i).plus.u u) x) =
      M.D x x ∧
    M.D (localAd ((rootAt M.p i).minus.u u) x) (localAd ((rootAt M.p i).minus.u u) x) =
      M.D x x := by
  let r := rootAt M.p i
  have ha := node_root i
  have hh := root_plus_term_two_minus M.rank.support M.nd M.rank r ha
  constructor
  · apply M.D_parameter ((d.mem_signedRoots _).mpr (.inl ha)) r.plus
      (M.lines.plus_nonzero ha) r.minus.vector_weight (M.lines.minus_nonzero ha) hh.1
    rw [r.coroot_bracket ha,M.D_simple i,M.B_swap]
    exact M.B_root ha
  apply M.D_parameter ((d.mem_signedRoots _).mpr (.inr (by rwa [neg_neg]))) r.minus
    (M.lines.minus_nonzero ha) (by rw [neg_neg]; exact r.plus.vector_weight)
    (M.lines.plus_nonzero ha) hh.2
  change M.B r.plus.vector r.minus.vector = M.D (G.model.ad r.plus.vector r.minus.vector)
    (G.model.ad r.plus.vector r.minus.vector)
  rw [G.model.ad_symm,r.coroot_bracket ha,M.D_simple i]
  exact M.B_root ha

theorem D_ad (g : G.Point K) (x : G.lie) :
    M.D (localAd g x) (localAd g x) = M.D x x := by
  apply by_simple M.red M.p (fun z => M.D (localAd z x) (localAd z x) = M.D x x)
    (by rw [localAd_one])
  · intro t u hu
    rw [localAd_mul,M.D_torus_ad,hu]
  intro i t u hu
  obtain ⟨hp,hm⟩ := M.D_simple_ad i t (localAd u x)
  rw [localAd_mul,localAd_mul,hp,hm,hu]
  exact ⟨rfl,rfl⟩

theorem null (x : G.lie) (hx : G.rsq x = 0) : M.D x x = 0 := by
  obtain ⟨P⟩ := packet M.red d ⟨x,hx⟩
  obtain ⟨g,hg⟩ := P.lie
  change x = localAd g (cascadeSumVec P.p P.C) at hg
  rw [hg,M.D_ad,cascadeSumVec,map_sum M.D,LinearMap.sum_apply]
  apply Finset.sum_eq_zero
  intro a ha
  exact M.D_neg (P.cascade.sub ha) (P.p.vectors_weight (P.cascade.sub ha)) _

include M in
theorem obstruction :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧
      (IsIntegrallyClosed G.Cone → ¬ IsReduced (A ⧸ Inversion.equations G.σ)) := by
  obtain ⟨a,ha,hc⟩ := M.s.nonzero
  obtain ⟨i,hi⟩ := M.detects (M.p.root _ ha).plus.vector_weight (M.lines.plus_nonzero ha)
    (fun hq => hc (M.vanishes _ hq))
  obtain ⟨q,hq,he⟩ := diagonal_poly M.D
  apply quadratic_obstruction M.red F.T (M.p.root a ha).coroot_mem
    (rootAt M.p i).coroot_mem hq
  · intro x hx
    rw [he,M.null x hx]
  rw [he,he,he,diagonal_add,← show M.B = cross M.D from rfl,
    M.B_coroot ha (rootAt M.p i).coroot_mem]
  exact fun h => mul_ne_zero hc hi (add_left_cancel (h.trans (add_zero _).symm))

end Frame

/-- A single component outside type C obstructs reducedness, even in
the presence of other components and without a product decomposition. -/
theorem nonreduced_block (red : G.Reductive) (h : ¬ AllC d) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧
      (IsIntegrallyClosed G.Cone → ¬ IsReduced (A ⧸ Inversion.equations G.σ)) := by
  by_cases hs : nullSpan G = ⊤
  · obtain ⟨r,n⟩ := root_structure K G red F d
    change ¬ ∀ i : Node d, InC i at h
    obtain ⟨i,hi⟩ := not_forall.mp h
    obtain ⟨s,hs'⟩ := active_scale r.support n
      ⟨i.val,node_root i,fun hq => hi (quiet_node hq)⟩
    exact (Frame.mk red hs r n s hs').obstruction
  obtain ⟨hl,hg⟩ := nonreduced_of_proper_span red hs
  exact ⟨hl,fun _ => hg⟩

/-- Every nonempty root system detected on simple coroots is excluded
from reducedness on the Lie side. The same conclusion holds on the
group side when the reduced Lie cone is normal. -/
theorem nonreduced (red : G.Reductive) (hr : d.roots.Nonempty) (hd : Detected d) :
    ¬ IsReduced (G.Q ⧸ G.polyD.equations) ∧
      (IsIntegrallyClosed G.Cone → ¬ IsReduced (A ⧸ Inversion.equations G.σ)) := by
  apply nonreduced_block (d := d) red
  intro hc
  obtain ⟨r,_⟩ := root_structure K G red F d
  obtain ⟨a,ha⟩ := hr
  obtain ⟨i,_⟩ := not_forall.mp (show ¬ ∀ i : Node d, Even (Lattice.pair a (d.coroot i.val))
    from hd a ha)
  obtain ⟨x,hx⟩ := InC.even (hc i) r.support
  exact hd _ (node_root x) hx

/-- The necessary condition in the language of Cartan diagrams and
actual simply connected affine groups. No normality hypothesis is
used on the Lie side. -/
theorem necessary (red : G.Reductive) (d : F.Data)
    (h : IsReduced (G.Q ⧸ G.polyD.equations) ∨
      (IsIntegrallyClosed G.Cone ∧ IsReduced (A ⧸ Inversion.equations G.σ))) :
    DerivedCover.Semisimple G ∧ DerivedCover.SimplyConnected G ∧ AllC d := by
  have hc : AllC d := by
    by_contra hh
    obtain ⟨hl,hg⟩ := nonreduced_block red hh
    exact h.elim hl (fun he => hg he.1 he.2)
  obtain ⟨hs,he⟩ := reduced_simply red hc (h.imp_right And.right)
  exact ⟨hs,he,hc⟩

end
end PhaseTwo.ManuscriptLate.Metric
