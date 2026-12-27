import SpinQuadraticValue

/-!
# Isomorphism to the released quadratic cover on the exact inverse-image quotient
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
open CharTwo.AffineGroup.Representation CharTwo.PhaseTwo.AC CharTwo.AstraSprint.Lines
open CharTwo.ExtensionA204.ConcreteExamples
open PhaseTwo.ManuscriptLate.Spin (parameter Cover equation incl t Double)
open BaseChange (along)
attribute [local instance] special_finite
variable {r : ℕ} [CharP K 2] {π : G.Hom (special K n alt)} {a : Axis π}

open DerivedCover
open PhaseTwo.ManuscriptLate.Spin (decompose preimage)
open DualTest (constant epsilon)
open CharTwo.Vertex CharTwo.FamilyFields PhaseTwo.Clauses

omit [CharP K 2] in
theorem double_iso [Nontrivial A] (q : A) (p : R →ₐ[K] S) (u : S)
    (w : A ≃ₐ[K] R) (h : AlphaTwoTorsor p u) (he : u^2 = p (w q)) :
    ∃ f : Double q ≃ₐ[K] S, (∀ a, f (incl q a) = p (w a)) ∧ f (t q) = u := by
  let v := p.comp w.toAlgHom
  have hq : Polynomial.eval₂ v.toRingHom u (equation q) = 0 := by
    rw [equation,Polynomial.eval₂_sub,Polynomial.eval₂_pow,Polynomial.eval₂_X,
      Polynomial.eval₂_C,sub_eq_zero]
    exact he
  let f : Double q →ₐ[K] S := AdjoinRoot.liftAlgHom _ v _ hq
  have h₀ (a : A) : f (incl q a) = p (w a) := AdjoinRoot.liftAlgHom_of _ _ _ _ _
  have h₁ : f (t q) = u := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hi : Function.Injective f := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a,b,rfl⟩ := decompose q z
    rw [map_add,map_mul,h₀,h₀,h₁] at hz
    obtain ⟨x,⟨hx,hx'⟩,_⟩ := h.translate (constant K S) (epsilon S)
      (by rw [sq,DualTest.epsilon_square])
    obtain ⟨ha,hb⟩ := BaseChange.independent p h.cover.injective u x hx hx' _ _ hz
    rw [(map_eq_zero_iff w w.injective).mp ha,(map_eq_zero_iff w w.injective).mp hb,
      map_zero,zero_mul,add_zero]
  have hs : Function.Surjective f := by
    let := p.toRingHom.toAlgebra
    obtain ⟨B,hb₀,hb₁⟩ := h.basis
    intro y
    have e := B.sum_repr y
    rw [Fin.sum_univ_two,hb₀,hb₁,Algebra.smul_def,Algebra.smul_def,mul_one] at e
    refine ⟨incl q (w.symm (B.repr y 0)) + incl q (w.symm (B.repr y 1)) * t q,?_⟩
    rw [map_add,map_mul,h₀,h₀,h₁,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply]
    exact e
  exact ⟨AlgEquiv.ofBijective f ⟨hi,hs⟩,h₀,h₁⟩

variable [IsAlgClosed K] [Algebra.FiniteType K A]
namespace Identification
variable (q : Identification a) (hs : Semisimple G) (hc : SimplyConnected G)
  (hπ : CentralIsogeny π) (red : (special K n alt).Reductive) (h : Full K n alt)
include hs hc hπ red h

theorem presentation (hr : r ≤ n) :
    ∃ (w : SO.Locus K n r alt ≃ₐ[K] ((special K n alt).Cone ⧸ rankIdeal K n r alt))
      (f : Cover K n r alt ≃ₐ[K] (G.Cone ⧸ Ideal.map π.pullN (rankIdeal K n r alt))),
      w.toAlgHom.comp (SO.translate K n r alt) =
        (Ideal.Quotient.mkₐ K (rankIdeal K n r alt)).comp (coneMap K n alt) ∧
      (∀ b, f (incl (parameter K n r alt) b) = along π.pullN (rankIdeal K n r alt) (w b)) ∧
      f (t (parameter K n r alt)) = q.quotientCoord (rankIdeal K n r alt) := by
  obtain ⟨w,hw,hv⟩ := q.parameter_square h hr
  let := rank_nontrivial h hr
  let := Function.Injective.nontrivial w.symm.injective
  obtain ⟨f,hf⟩ := double_iso _ _ _ w (q.rank_torsor hs hc hπ red h hr) hv
  exact ⟨w,f,hw,hf⟩

include q in
theorem normal (hl : 1 ≤ r) (hr : r ≤ n) (he : alt = true → Even r) :
    let B := G.Cone ⧸ Ideal.map π.pullN (rankIdeal K n r alt)
    IsDomain B ∧ IsIntegrallyClosed B ∧ Gorenstein B := by
  obtain ⟨_,f,_⟩ := q.presentation hs hc hπ red h hr
  obtain ⟨hd,hi,hg⟩ := preimage K hl hr he
  let := Function.Injective.isDomain _ f.symm.injective
  exact ⟨inferInstance,IsIntegrallyClosed.of_equiv f.toRingEquiv,
    gorenstein_equiv f.symm.toRingEquiv hg⟩

#print axioms presentation
#print axioms normal
end Identification

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
