import SpinCliffordScheme
import SpinConeTorsor

/-!
# The inverse image on the Clifford group scheme itself
-/
namespace PhaseTwo.ManuscriptLate.SpinComparison.Clifford
noncomputable section
open SO (Space Index End form Tail)
open Minors (Letter e f)
set_option autoImplicit false
set_option maxHeartbeats 960000
set_option synthInstance.maxHeartbeats 140000
open CharTwo CharTwo.AffineGroup
variable {n : ℕ} {alt : Bool} {K A R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A}
open OrbitOpen (Cartesian Fppf)
open DerivedCover
open BaseChange (along)
attribute [local instance] special_finite Sp.finite tensor_finiteType
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

/-- The inverse image in the restricted cone, with its Cartesian square,
the explicitly free fppf translation map, and the orbit and ring properties. -/
structure Geometry (p : G.Hom (special K n alt)) : Prop where
  source : Semisimple G
  target : (special K n alt).Reductive
  cover : SchemeCover p
  fppf : Fppf p.pull.toRingHom
  ordinary : ∀ r, r ≤ n →
    Nonempty (SO.Ordinary K n r alt ≃ₐ[K] ((special K n alt).Cone ⧸ rankIdeal K n r alt))
  square : ∀ r, Cartesian p.pullN (Ideal.Quotient.mkₐ K (rankIdeal K n r alt))
    (along p.pullN (rankIdeal K n r alt)) (Ideal.Quotient.mkₐ K _)
  torsor : ∀ r, r ≤ n → ∃ u, AlphaTwoTorsor (along p.pullN (rankIdeal K n r alt)) u
  preimage : ∀ r, 1 ≤ r → r ≤ n → (alt = true → Even r) →
    Small.Result source.reductive (Ideal.map p.pullN (rankIdeal K n r alt))

/-- The source and map are the specified release family. The intrinsic
conjugation map is characterized without mentioning that family. -/
structure Matched (red : G.Reductive) (V : Small.Family G n alt)
    (a : Axis (projection red V)) : Prop where
  split : SplitCover red V
  exact_ideal : ∀ r, Ideal.map (projection red V).pullN (rankIdeal K n r alt) =
    Small.preimageIdeal red V r
  vector : Geometry (projection red V)
  clifford : ∃ e : Identification a, e.coordinates.groupScheme = G ∧
    Conjugation e.coordinates e.represented ∧ e.represented.pull = (projection red V).pull ∧
    Geometry e.represented

variable {red : G.Reductive} {V : Small.Family G n alt} {a : Axis (projection red V)}

theorem matched (h : SplitCover red V) (hs : Semisimple G) (hc : SimplyConnected G)
    (e : Identification a)
    (hr : ∀ r, 1 ≤ r → r ≤ n → (alt = true → Even r) → RankBridge red V r) :
    Matched red V a := by
  have geom : Geometry (projection red V) := by
    refine ⟨hs,h.reductive,⟨red,h.cover,hc⟩,h.fppf,fun _ hu => h.full.rank_quotient hu,
      fun _ => BaseChange.cartesian _ _,fun r hu => ?_,fun r hl hu he => (hr r hl hu he).upstairs⟩
    exact ⟨_,e.rank_torsor hs hc h.cover h.reductive h.full hu⟩
  exact ⟨h,preimage_eq red V,geom,e,e.recovered,e.conjugates,e.represented_pull,
    e.property (fun _ p => Geometry p) geom⟩

theorem Matched.intrinsic (h : Matched red V a) :
    ∃ Q : (spinFunctor K n alt).Coordinates A, Q.groupScheme = G ∧
      ∃! p : Q.groupScheme.Hom (special K n alt),
        Conjugation Q p ∧ p.pull = (projection red V).pull ∧ Geometry p ∧
        ∀ (T : Type) [CommRing T] [Algebra K T] (x : Q.groupScheme.Point T),
          p.point x = 1 ↔ ∃ r : T, r^2 = 1 ∧
            (readSpin Q x).val = algebraMap T (algebra n alt T) r := by
  obtain ⟨e,he,hp,hq,hg⟩ := h.clifford
  exact ⟨_,he,_,⟨hp,hq,hg,fun _ _ _ x => e.represented_kernel x⟩,
    fun _ k => Conjugation.unique k.1 hp⟩

/-- Every special matrix has a Clifford lift after a single fppf base change.
The lift acts by conjugation on all vectors over the new ring. -/
theorem Matched.local_lift (h : Matched red V a) (g : End n alt R) (hg : SpecialTest K g) :
    ∃ (T : Type) (_ : CommRing T) (_ : Algebra K T) (u : R →ₐ[K] T), Fppf u.toRingHom ∧
      ∃ z : Spin n alt T, ∀ x : Space n alt T,
        z.val * ι x * reversal z.val = ι ((g.map u).mulVec x) := by
  obtain ⟨e,_⟩ := h.clifford
  obtain ⟨T,_,_,u,hu,y,hy⟩ := h.split.lift g hg
  exact ⟨T,_,_,u,hu,e.equiv T y,fun x => by rw [e.action,hy]⟩

#print axioms Matched.intrinsic
#print axioms Matched.local_lift

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
