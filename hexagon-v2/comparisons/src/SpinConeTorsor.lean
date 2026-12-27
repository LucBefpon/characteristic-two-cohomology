import SpinQuotientSquare

/-!
# The actual α₂-torsor on closed loci of the split orthogonal cone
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
open ConeDescent (values values_ext values_map values_pull values_apply)
open DerivedCover
attribute [local instance] special_finite
variable [CharP K 2] {π : G.Hom (special K n alt)} {a : Axis π}

open BaseChange (along)
open DualTest (epsilon epsilon_square constant)
open OrbitOpen (Cartesian)
variable [IsAlgClosed K]

theorem rank_nontrivial (h : Full K n alt) {r : ℕ} (hr : r ≤ n) :
    Nontrivial ((special K n alt).Cone ⧸ rankIdeal K n r alt) := by
  apply Ideal.Quotient.nontrivial_iff.mpr
  intro he
  have hm : (1 : _) ∈ SO.matrixIdeal K n r alt := by
    rw [← h.rank_comap hr,he,Ideal.comap_top]
    exact trivial
  simp only [SO.matrixIdeal,Ideal.mem_iInf,RingHom.mem_ker] at hm
  have hz := hm _ (SO.ref_mem alt n r K)
  rw [map_one] at hz
  exact one_ne_zero hz

variable [Algebra.FiniteType K A]

namespace Identification
variable (e : Identification a) (hs : Semisimple G) (hc : SimplyConnected G)
    (hπ : CentralIsogeny π) (I : Ideal (special K n alt).Cone)

def quotientCoord : G.Cone ⧸ I.map π.pullN := Ideal.Quotient.mkₐ K _ e.coneCoord

include hs hc hπ

theorem shift_along (y : (G.Cone ⧸ I.map π.pullN) →ₐ[K] R) (t : R) (ht : t^2 = 0) :
    ∃ x : (G.Cone ⧸ I.map π.pullN) →ₐ[K] R,
      x.comp (along π.pullN I) = y.comp (along π.pullN I) ∧
      x (e.quotientCoord I) = y (e.quotientCoord I) + t ∧
      ∀ f, values (x.comp (Ideal.Quotient.mkₐ K _)) f =
        t * algebraMap K R (f a.line) + values (y.comp (Ideal.Quotient.mkₐ K _)) f := by
  let q := Ideal.Quotient.mkₐ K (I.map π.pullN)
  obtain ⟨z,hz,hu,hv⟩ := e.shift hs hc hπ (y.comp q) t ht
  obtain ⟨x,⟨hx,hq⟩,_⟩ := (BaseChange.cartesian π.pullN I).lift
    (y.comp (along π.pullN I)) z hz.symm
  refine ⟨x,hx,?_,?_⟩
  · exact (DFunLike.congr_fun hq e.coneCoord).trans hu
  rw [hq]
  exact hv

theorem torsor_along (red : (special K n alt).Reductive)
    [Nontrivial ((special K n alt).Cone ⧸ I)] :
    AlphaTwoTorsor (along π.pullN I) (e.quotientCoord I) := by
  have hi := BaseChange.injective π.pullN I (nullcone_torsor hs hc red hπ).1
  let := Function.Injective.nontrivial hi
  let : Algebra.FiniteType K (special K n alt).Cone :=
    Algebra.FiniteType.of_surjective _ (special K n alt).polyD.restrict_surjective
  let := Algebra.FiniteType.isNoetherianRing K (special K n alt).Cone
  obtain ⟨b,hb⟩ := e.cone_square hs.reductive hπ
  let u := Ideal.Quotient.mkₐ K I b
  have hu : (e.quotientCoord I)^2 = along π.pullN I u := by
    rw [quotientCoord,← map_pow,hb]
    rfl
  apply alphaTwo_of_quadratic _ _ u hu (BaseChange.span π.pullN I e.coneCoord
    (e.cone_span hs.reductive hπ))
  let T := G.Cone ⧸ I.map π.pullN
  obtain ⟨x,hx,he,_⟩ := e.shift_along hs hc hπ I (constant K T) (epsilon T)
    (by rw [sq,epsilon_square])
  exact BaseChange.independent _ hi (e.quotientCoord I) x hx he

theorem act_values (red : (special K n alt).Reductive)
    [Nontrivial ((special K n alt).Cone ⧸ I)]
    (y : (G.Cone ⧸ I.map π.pullN) →ₐ[K] R) (t : R) (ht : t^2 = 0)
    (f : Module.Dual K G.lie) :
    values (((e.torsor_along hs hc hπ I red).act y t ht).comp (Ideal.Quotient.mkₐ K _)) f =
      t * algebraMap K R (f a.line) + values (y.comp (Ideal.Quotient.mkₐ K _)) f := by
  obtain ⟨x,hx,he,hv⟩ := e.shift_along hs hc hπ I y t ht
  rw [← (e.torsor_along hs hc hπ I red).unique y x t ht hx he]
  exact hv f

theorem rank_torsor (red : (special K n alt).Reductive) (h : Full K n alt)
    {r : ℕ} (hr : r ≤ n) :
    AlphaTwoTorsor (along π.pullN (rankIdeal K n r alt))
      (e.quotientCoord (rankIdeal K n r alt)) := by
  let := rank_nontrivial h hr
  exact e.torsor_along hs hc hπ _ red

#print axioms torsor_along
#print axioms act_values
#print axioms rank_torsor
end Identification

end
end PhaseTwo.ManuscriptLate.SpinComparison.Clifford
