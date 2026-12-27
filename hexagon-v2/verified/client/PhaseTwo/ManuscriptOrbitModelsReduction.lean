import PhaseTwo.ConeAll

/-!
# Two homogeneous reductions of a tangent cone

At an arbitrary normalizer the group tangent cone has two descriptions,
one using that normalizer and one using the open label. Passing through
the common quotient by nilpotents preserves the full grading. Thus it
also preserves the marked vertex of each reduced cone.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Models

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {n : Ideal B} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}
    {u : Tangent m →ₐ[K] Tangent n} {v : Tangent m →ₐ[K] Tangent p}

theorem same_reduction (h : Compares K m n) (h' : Compares K m p) :
    Equivalent K n p := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨v,hv⟩ := h'
  refine ⟨hu.iso.symm.trans hv.iso,?_⟩
  intro q b hb
  obtain ⟨a,ha,rfl⟩ := hu.graded.onto hu.surjective hb
  change hv.iso (hu.iso.symm (u a)) ∈ _
  rw [← hu.iso_mk,AlgEquiv.symm_apply_apply,hv.iso_mk]
  exact hv.graded ha

def Augmentation (f : Tangent m →ₐ[K] K) : Prop :=
  ∀ ⦃q : ℕ⦄, q ≠ 0 → ∀ ⦃a : Tangent m⦄, a ∈ piece K m q → f a = 0

theorem Augmentation.comp {f : Tangent n →ₐ[K] K} (h : Augmentation f)
    (hu : Preserves u) : Augmentation (f.comp u) := fun _ hq _ ha => h hq (hu ha)

theorem Augmentation.unique {f g : Tangent (RingHom.ker x) →ₐ[K] K}
    (hf : Augmentation f) (hg : Augmentation g) : f = g := by
  apply AlgHom.ext
  intro a
  induction a using gr_induction _ with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | hom q a ha =>
    by_cases hq : q = 0
    · subst q
      have h : term (adic (RingHom.ker x)) 0 a ha =
          algebraMap K (Tangent (RingHom.ker x)) (x a) := by
        rw [gr_algebraMap,term_eq_iff,adic,pow_one,RingHom.mem_ker,map_sub,x.commutes,
          Algebra.algebraMap_self_apply,sub_self]
      rw [h,f.commutes,g.commutes]
    have hm : term (adic (RingHom.ker x)) q a ha ∈ piece K (RingHom.ker x) q :=
      mem_piece.mpr ⟨_,_,rfl⟩
    rw [hf hq hm,hg hq hm]

def Conical (x : R →ₐ[K] K) : Prop :=
  ∃ e : Tangent (RingHom.ker x) ≃ₐ[K] R, Augmentation (x.comp e.toAlgHom)

theorem Conical.change (h : Conical y) (e : R ≃ₐ[K] B) (he : y.comp e.toAlgHom = x) :
    Conical x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := equivalent_equiv e he
  refine ⟨(b.trans a).trans e.symm,?_⟩
  intro q hq t ht
  change x (e.symm (a (b t))) = 0
  exact (DFunLike.congr_fun he _).symm.trans (by
    rw [AlgHom.comp_apply,AlgEquiv.coe_toAlgHom,AlgEquiv.apply_symm_apply]
    exact ha hq (hb ht))

theorem Conical.iso (h : Conical x) (h' : Conical y)
    (ht : Equivalent K (RingHom.ker x) (RingHom.ker y)) :
    ∃ e : R ≃ₐ[K] B, y.comp e.toAlgHom = x := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  obtain ⟨c,hc⟩ := ht
  refine ⟨(a.symm.trans c).trans b,AlgHom.ext fun t => ?_⟩
  have hh := DFunLike.congr_fun ((hb.comp hc).unique ha) (a.symm t)
  change y (b (c (a.symm t))) = x (a (a.symm t)) at hh
  rw [AlgEquiv.apply_symm_apply] at hh
  exact hh

end PhaseTwo.ManuscriptOrbit.Models
