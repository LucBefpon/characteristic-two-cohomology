import PhaseTwo.ManuscriptDegreesGroupRing

/-! # A basis respecting all torus weights in each degree -/

namespace PhaseTwo.ManuscriptDegrees
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 120000

open CharTwo.Vertex Module CharTwo.Symbol
namespace Rational
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag}
    (red : G.Reductive) (d : F.Data)
local notation "B" => Untwist K G.H

namespace Residue
variable {M : Type} [AddCommGroup M] (u : F.P →+ M)

def mass {P : Type} [AddCommGroup P] (x : Group P) : P :=
  ∑ i ∈ x.coeff.support, x.coeff i • i

theorem weight_basis (q : ℕ) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → F.P) (b : Module.Basis ι K (G.untwistGrading.part q)),
      (∀ i, (b i).val ∈ d.weight (G.cupUntwist red.smooth).rep (a i)) ∧
      ∑ i, a i = mass (d.cupChar red q) := by
  let U := G.untwistGrading.part q
  have : Module.Finite K U := by unfold U;rw [untwistGrading_nat];exact cup_untwist_finite G q
  let S := (d.cupChar red q).coeff.support
  let V (i : S) := Rational.part red d q i.val
  let (i : S) : Module.Finite K (V i) := Rational.finite_part red d _ _
  let ι := Σ i : S, Fin (finrank K (V i))
  let w : ι → F.P := fun i => i.1.val
  let e (i : S) := Module.finBasis K (V i)
  let v : ι → U := fun i => ⟨(e i.1 i.2).val,(e i.1 i.2).property.1⟩
  have hv (i : ι) : (v i).val ∈ d.weight (G.cupUntwist red.smooth).rep (w i) :=
    (e i.1 i.2).property.2
  have hi : LinearIndependent K v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rintro ⟨i,k⟩
    have he : ∑ j, c ⟨i,j⟩ • e i j = 0 := by
      apply (show Function.Injective (V i).subtype from Subtype.val_injective)
      have h := congrArg (((d.split (G.cupUntwist red.smooth).rep).proj i.val).comp U.subtype) hc
      rw [map_sum,map_zero,Fintype.sum_sigma,Finset.sum_eq_single i] at h
      · rw [map_sum,map_zero]
        refine Eq.trans (Finset.sum_congr rfl (fun j _ => ?_)) h
        rw [map_smul,map_smul,LinearMap.comp_apply]
        exact congrArg (c ⟨i,j⟩ • ·) ((d.split (G.cupUntwist red.smooth).rep).proj_same (hv ⟨i,j⟩)).symm
      · intro l _ hne
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [map_smul,LinearMap.comp_apply,Submodule.subtype_apply,(d.split (G.cupUntwist red.smooth).rep).proj_other (show i.val ≠ w ⟨l,j⟩ from
          fun h => hne (Subtype.ext h.symm)) (hv ⟨l,j⟩),smul_zero]
      exact fun h => (h (Finset.mem_univ i)).elim
    exact (Fintype.linearIndependent_iff.mp (e i).linearIndependent) _ he k
  have hS : S.sup (Rational.part red d q) = U := by
    let f : F.P →+ F.P := 0
    have he : part red d f q 0 = U := by
      apply inf_eq_left.mpr
      exact fun _ _ i h => (h rfl).elim
    have h := (part_sup red d f q 0).symm.trans he
    simpa only [f,AddMonoidHom.zero_apply,Finset.filter_true] using h
  have hc : Fintype.card ι = finrank K U := by
    rw [←hS,sup_rank]
    simp only [ι,V,Fintype.card_sigma,Fintype.card_fin]
    exact Finset.sum_coe_sort S (fun i => finrank K (Rational.part red d q i))
  let b := basisOfLinearIndependentOfCardEqFinrank' v hi hc
  refine ⟨ι,inferInstance,w,b,?_,?_⟩
  · intro i
    have he : b i = v i := Module.Basis.mk_apply _ _ _
    rw [he]
    exact hv i
  rw [Fintype.sum_sigma,mass,←Finset.sum_coe_sort S (fun i => (d.cupChar red q).coeff i • i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [w]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
  dsimp only [V]
  rw [cupChar_coeff,←Rational.nat_part,natCast_zsmul]



theorem zero_mass (q : ℕ) : mass (d.cupChar red q) = 0 := by
  let U := G.untwistGrading.part q
  let Y := G.cupUntwist red.smooth
  let V : G.Point K →* Module.End K U := {
    toFun g := (Y.rep.onPoints g).restrict (fun x hx => untwistGrading_stable red.smooth q g x hx)
    map_one' := by
      ext x
      change Y.rep.onPoints 1 _ = _
      rw [map_one]
      rfl
    map_mul' := fun g h => by
      ext x
      change Y.rep.onPoints (g*h) _ = _
      rw [map_mul]
      rfl }
  let χ : G.Point K →* K := (LinearMap.det (A := K) (M := ↥U)).comp V
  obtain ⟨hf,hz⟩ := d.adjoint_characters red
  have hχ : ∀ g, LinearMap.det (V g) = 1 := by
    apply hf χ
    intro g hg
    have he : V g = LinearMap.id := by
      ext x
      change Y.rep.onPoints g x.val = x.val
      rw [AlgebraAction.act_rep]
      unfold Y cupUntwist
      rw [AlgebraAction.untwist_act,hz g hg,Untwist.of_val]
    change LinearMap.det (V g) = (1 : K)
    rw [he,LinearMap.det_id]
  obtain ⟨ι,hι,a,b,hb,hm⟩ := weight_basis red d q
  rw [←hm]
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  have ht' (i : ι) : V (F.T.τ t) (b i) = (character (a i) t : K) • b i := by
    apply Subtype.ext
    have hw := (d.weights.mem_eig _).mp (hb i) (F.T.τ t) ⟨t,rfl⟩
    exact hw.trans (congrArg (· • _) (F.T.χ_apply (a i) t))
  have he : LinearMap.toMatrix b b (V (F.T.τ t)) =
      Matrix.diagonal (fun i => (character (a i) t : K)) := by
    ext i j
    rw [LinearMap.toMatrix_apply,ht',map_smul,Module.Basis.repr_self,Finsupp.smul_apply,
      Finsupp.single_apply,Matrix.diagonal_apply]
    by_cases hij : i = j
    · simp [hij]
    simp [hij,Ne.symm hij]
  have hd := hχ (F.T.τ t)
  rw [←LinearMap.det_toMatrix b,he,Matrix.det_diagonal] at hd
  have hs (S : Finset ι) : (character (∑ i ∈ S, a i) t : K) = ∏ i ∈ S, (character (a i) t : K) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi,Finset.prod_insert hi,character_add,Units.val_mul,ih]
  apply ht
  rw [character_zero]
  exact Units.ext ((hs Finset.univ).trans hd)

end Residue
end Rational

end
end PhaseTwo.ManuscriptDegrees
