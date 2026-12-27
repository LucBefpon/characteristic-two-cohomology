import PhaseTwo.ManuscriptEarlyKoszulDenominator
import PhaseTwo.ManuscriptEarlyKoszulVectorCoeff

/-! # Comparison after translating the differential -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Cartier CharTwo.Lattice CharTwo.Symbol CharTwo.Highest
open CharTwo.Vertex CharTwo.Vertex.FRegular PhaseTwo.ManuscriptProduct
open scoped Classical Pointwise
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}
  {F : G.Flag} {d : F.Data} {R : RingParts K A I} {μ ν : F.P} {a b : D I}
  {n p : ℕ}

variable {X Y Z : Slots I} {f : Arrow R X Y} {S : Series d R} {q : d.SectionData}
  {x y : X.idx → A} {u v : A}

variable {U V : Slots I} (S : Series d R) (g : G.Point K)

def Series.rotate : Scalar R R where
  hom := (Arc.leftPull g).toRingHom
  mem {a x} hx := by
    by_cases h : x = 0
    · rw [h,map_zero];exact Submodule.zero_mem _
    rw [S.piece (R.pos hx h)]
    exact d.inducedSpace_stable _ g _ (S.mem hx)

omit [Fintype I] [Algebra.FiniteType K A] in
theorem Series.rotate_inv (x : A) : (S.rotate g).hom ((S.rotate g⁻¹).hom x) = x := by
  change G.regularL g (G.regularL g⁻¹ x) = x
  rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one,one_apply_eq_self]

omit [Fintype I] [Algebra.FiniteType K A] in
theorem Series.rotate_cancel (f : Arrow R X Y) :
    (S.rotate g).mat ((S.rotate g⁻¹).mat f) = f :=
  Arrow.ext fun _ => funext fun _ => S.rotate_inv g _

omit [Fintype I] [Algebra.FiniteType K A] in
theorem Series.rotate_one (f : Arrow R X Y) : (S.rotate 1).mat f = f := by
  apply Arrow.ext
  intro i
  funext j
  change G.regularL 1 (f.col i j) = _
  rw [map_one,one_apply_eq_self]

theorem Series.rotate_cycle (hx : x ∈ cycles f (S.twist q μ) a) :
    (S.rotate g).hom ∘ x ∈ cycles ((S.rotate g).mat f) (S.twist q μ) a := by
  refine cycles_iff.mpr ⟨rows_iff.mpr (fun i => ?_),?_⟩
  · by_cases h : x i = 0
    · rw [Function.comp_apply,h,map_zero];exact Submodule.zero_mem _
    rw [S.twist_eq q _ (sub_nonneg.mpr (cycle_support hx i h))]
    exact d.inducedSpace_stable _ g _ (cycle_coord hx i)
  rw [Scalar.act,(cycles_iff.mp hx).2]
  exact funext fun _ => map_zero _

omit [Algebra.FiniteType K A] in
theorem Series.compare (hf : Stage R n f) {k : Arrow R U V} (hk : Stage R n k) :
    ∃ (u : Arrow R X U) (v : Arrow R U X) (s : Arrow R Y V) (t : Arrow R V Y),
      k.comp u = s.comp ((S.rotate g⁻¹).mat f) ∧ f.comp v = t.comp ((S.rotate g).mat k) ∧
      v.comp ((S.rotate g).mat u) = Arrow.id R X := by
  induction hf generalizing U V with
  | start =>
    cases hk with
    | start =>
      let O := origin I
      refine ⟨Arrow.id R O,Arrow.id R O,Arrow.id R O,Arrow.id R O,?_,?_,?_⟩
      · rw [Scalar.zero,Arrow.zero_comp,Arrow.comp_zero]
      · rw [Scalar.zero,Arrow.zero_comp,Arrow.comp_zero]
      · rw [Scalar.id,Arrow.id_comp]
  | @step m X Y Z p f hp' hp hc hl hm ih =>
    cases hk with
    | @step _ U V W l k hl' hu hc' hk' _ =>
      obtain ⟨s,t,r,w,hs,ht,he⟩ := ih hl'
      have hz := Stage.chain hc
      have hz' := Stage.chain hc'
      obtain ⟨u,hu'⟩ := Leads.factor hk' hp (k := s.comp ((S.rotate g⁻¹).mat f)) (by
        rw [← Arrow.assoc,hs,Arrow.assoc,← Scalar.comp,hz,Scalar.zero,Arrow.comp_zero])
      obtain ⟨v,hv⟩ := Leads.factor hl hu (k := t.comp ((S.rotate g).mat k)) (by
        rw [← Arrow.assoc,ht,Arrow.assoc,← Scalar.comp,hz',Scalar.zero,Arrow.comp_zero])
      refine ⟨u,v,s,t,hu',hv,?_⟩
      have h : Stage R (m+1) f := .step hp' hp hc hl hm
      apply h.cancel hp
      rw [← Arrow.assoc,hv,Arrow.assoc,← Scalar.comp,hu',Scalar.comp,S.rotate_cancel g,
        ← Arrow.assoc,he,Arrow.id_comp,Arrow.comp_id]

end
end PhaseTwo.Manuscript.Koszul
