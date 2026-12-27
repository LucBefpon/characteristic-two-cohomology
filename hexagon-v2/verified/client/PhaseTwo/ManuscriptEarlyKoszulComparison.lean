import PhaseTwo.ManuscriptEarlyKoszulDiagonal

/-! # Splitting of the comparison maps in each pure degree -/

namespace PhaseTwo.Manuscript.Koszul
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {I K A : Type} [Fintype I] [Field K] [CommRing A] [Algebra K A]
variable {R : RingParts K A I} {a b c : D I} {X Y Z : Slots I}
variable {n r : ℕ} {f : Arrow R X Y} {g : Arrow R Y Z}

variable {U V W : Slots I} {S T : RingParts K A I}
variable {J : Type} [Fintype J]

variable {c : Scalar R S} {σ : Expand S R J} (P : Pairing c σ)

include P in
theorem Pairing.compare (hf : Stage R n f) {k : Arrow S U V} (hk : Stage S n k) :
    ∃ (u : Arrow S X U) (v : Arrow R (layers U J) X)
      (s : Arrow S Y V) (t : Arrow R (layers V J) Y),
      k.comp u = s.comp (c.mat f) ∧ f.comp v = t.comp (σ.arrow k) ∧
      v.comp ((σ.arrow u).comp (diag R X P.mem)) = Arrow.id R X := by
  induction hf generalizing U V with
  | start =>
    cases hk with
    | start =>
      obtain ⟨j,hj⟩ := P.split
      let O := origin I
      refine ⟨Arrow.id S O,select R O j,Arrow.id S O,select R O j,?_,?_,?_⟩
      · rw [c.zero,Arrow.zero_comp,Arrow.comp_zero]
      · rw [σ.arrow_zero,Arrow.zero_comp,Arrow.comp_zero]
      · have h := P.natural (Arrow.id R O)
        rw [c.id,Arrow.comp_id] at h
        rw [h,select_diag _ j hj]
  | @step m X Y Z g f hg hp hc hl hm ih =>
    cases hk with
    | @step _ U V W l k hl' hu hc' hk' _ =>
      obtain ⟨s,t,r,w,hs,ht,he⟩ := ih hl'
      have hz := Stage.chain hc
      have hz' := Stage.chain hc'
      obtain ⟨u,hu'⟩ := Leads.factor hk' hp (k := s.comp (c.mat f)) (by
        rw [← Arrow.assoc,hs,Arrow.assoc,← c.comp,hz,c.zero,Arrow.comp_zero])
      have huu : (layers U J).Pure (m+1) := fun i => hu i.1
      obtain ⟨v,hv⟩ := Leads.factor hl huu (k := t.comp (σ.arrow k)) (by
        rw [← Arrow.assoc,ht,Arrow.assoc,← σ.comp,hz',σ.arrow_zero,Arrow.comp_zero])
      refine ⟨u,v,s,t,hu',hv,?_⟩
      have h : Stage R (m+1) f := .step hg hp hc hl hm
      apply h.cancel hp
      rw [← Arrow.assoc,hv,Arrow.assoc,← Arrow.assoc (σ.arrow k),← σ.comp,hu',σ.comp,
        Arrow.assoc (σ.arrow s),P.natural,← Arrow.assoc (σ.arrow s),← Arrow.assoc,he,
        Arrow.id_comp,Arrow.comp_id]

end
end PhaseTwo.Manuscript.Koszul
