import PhaseTwo.ManuscriptSpringerExceptional

/-!
# Equations on the finite union containing the critical locus
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open MvPolynomial

def centralCritical (K : Type) [Field K] [Algebra K A] (χ : Fin r → A) : Ideal A :=
  (critical K χ).comap (Ideal.Quotient.mk (Ideal.span (Set.range χ)))

theorem central_dimension (K : Type) [Field K] [Algebra K A] (χ : Fin r → A) :
    ringKrullDim (A ⧸ centralCritical K χ) =
      ringKrullDim ((A ⧸ Ideal.span (Set.range χ)) ⧸ critical K χ) := by
  let q := (Ideal.Quotient.mkₐ K (critical K χ)).comp (Ideal.Quotient.mkₐ K _)
  have hq : Function.Surjective q :=
    (Ideal.Quotient.mkₐ_surjective K _).comp (Ideal.Quotient.mkₐ_surjective K _)
  have he : centralCritical K χ = RingHom.ker q := by
    ext a
    change Ideal.Quotient.mk (Ideal.span (Set.range χ)) a ∈ critical K χ ↔
      Ideal.Quotient.mk (critical K χ) (Ideal.Quotient.mk _ a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
  rw [he]
  exact (Ideal.quotientKerAlgEquivOfSurjective hq).toRingEquiv.ringKrullDim

theorem central_mem (e : Equations p G (Ideal.span (Set.range χ))) {a : A}
    (h : ∀ y : G.Point K, Power p y → ¬ FullRank χ y.eval → y.eval a = 0) :
    a ∈ centralCritical K χ := by
  rw [centralCritical,Ideal.mem_comap,critical,Submodule.mem_iInf]
  intro z
  let y : G.Point K := ⟨z.val.comp (Ideal.Quotient.mkₐ K _)⟩
  apply h y _ z.property
  apply e.support
  intro b hb
  change z.val (Ideal.Quotient.mk _ b) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb,map_zero]

def moved (g : G.Point K) (z : Patch G ι) : A →ₐ[K] MvPolynomial ι K :=
  (base _ g * z * (base _ g)⁻¹).eval

theorem moved_apply (g : G.Point K) (z : Patch G ι) (t : ι → K) (a : A) :
    (g*atPoint z t*g⁻¹).eval a = MvPolynomial.aeval t (moved g z a) := by
  unfold moved
  rw [← Point.extend_eval,map_mul,map_mul,map_inv,extend_base]
  rfl

namespace Cells
variable (c : Cells p G ι)

abbrev Twice (i : ι) := {j // j ≠ i} ⊕ {j // j ≠ i}

def Pieces (χ : Fin r → A) (I : Ideal A) : Prop :=
  (∃ f : A →ₐ[K] (MvPolynomial (ι ⊕ ι) K ⧸ c.exceptional χ), I = RingHom.ker f) ∨
  ∃ i : ι, ∃ f : A →ₐ[K] MvPolynomial (Twice i) K, I = RingHom.ker f

variable [Fact p.Prime] [CharP K p]

theorem local_ideals (g : G.Point K) (he : Ideal.span (Set.range χ) = traceIdeal G) :
    ∃ I : Option (↥c.simple) → Ideal A, (∀ i, c.Pieces χ (I i)) ∧
      ∀ a : A, (∀ i, a ∈ I i) → ∀ t : ι ⊕ ι → K,
        ¬FullRank χ (g * atPoint (product c.l c.u) t * g⁻¹).eval →
          (g * atPoint (product c.l c.u) t * g⁻¹).eval a = 0 := by
  choose w hw using fun i : c.simple => (c.factor i.val i.property).compress
  let f := (Ideal.Quotient.mkₐ K (c.exceptional χ)).comp (moved g (product c.l c.u))
  let I : Option (↥c.simple) → Ideal A
    | none => RingHom.ker f
    | some i => RingHom.ker (moved g (w i))
  refine ⟨I,?_,fun a ha t hn => ?_⟩
  · rintro (_|i)
    · exact .inl ⟨f,rfl⟩
    exact .inr ⟨i.val,_,rfl⟩
  by_cases h : ∀ i ∈ c.simple, t (.inr i) ≠ 0
  · have ht : Power p (atPoint (product c.l c.u) t) := by
      rw [at_product]
      exact (c.unipotent _).conjugate _
    have hp : ¬FullRank χ (atPoint (product c.l c.u) t).eval :=
      fun hr => hn (full_conj he ht.trace hr g)
    rw [moved_apply]
    have hm : moved g (product c.l c.u) a ∈ c.exceptional χ :=
      Ideal.Quotient.eq_zero_iff_mem.mp (ha none)
    rw [exceptional,Submodule.mem_iInf] at hm
    exact hm ⟨t,(c.eval_boundary t).mpr h,hp⟩
  push Not at h
  obtain ⟨i,hi,hz⟩ := h
  obtain ⟨v,hv⟩ := hw ⟨i,hi⟩ t hz
  rw [hv,moved_apply]
  have hm : moved g (w ⟨i,hi⟩) a = 0 := ha (some ⟨i,hi⟩)
  rw [hm,map_zero]

theorem ideals [IsAlgClosed K] [Algebra.FiniteType K A]
    (he : Ideal.span (Set.range χ) = traceIdeal G) :
    ∃ (κ : Type) (_ : Fintype κ) (I : κ → Ideal A), (∀ i, c.Pieces χ (I i)) ∧
      ⨅ i, I i ≤ centralCritical K χ := by
  obtain ⟨s,d,hd⟩ := c.cover
  choose I hi hm using fun j => c.local_ideals (d j) he
  refine ⟨↥s × Option (↥c.simple),inferInstance,fun i => I i.1 i.2,
    fun i => hi i.1 i.2,?_⟩
  intro a ha
  rw [Submodule.mem_iInf] at ha
  apply central_mem (p := p) (G := G) (by rw [he]; exact trace_equations _ _)
  intro y hy hn
  obtain ⟨j,t,rfl⟩ := hd y hy
  exact hm j a (fun i => ha (j,i)) t hn

end Cells

end
end PhaseTwo.ManuscriptSpringer
