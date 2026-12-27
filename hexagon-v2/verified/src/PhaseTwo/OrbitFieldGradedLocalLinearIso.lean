import PhaseTwo.OrbitFieldGradedLocalPolynomial

/-! # Every linear isomorphism extends uniquely at regular marks -/

namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}


open AffineGroup.OrbitRank MvPolynomial Module

variable {q : A →ₐ[K] K}

theorem respects_of_linear {u : Tangent (RingHom.ker q) →ₐ[K] Tangent n}
    (hl : ∀ x ∈ piece K (RingHom.ker q) 1, u x ∈ piece K n 1) : Cone.Preserves u := by
  intro r x hx
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hx
  clear hx
  induction r generalizing a with
  | zero =>
    have he : term (adic (RingHom.ker q)) 0 a ha =
        algebraMap K (Tangent (RingHom.ker q)) (q a) := by
      rw [gr_algebraMap,term_eq_iff,adic,pow_one,RingHom.mem_ker,map_sub,
        AlgHom.commutes,Algebra.algebraMap_self_apply,sub_self]
    rw [he,AlgHom.commutes,gr_algebraMap]
    exact mem_piece.mpr ⟨_,_,rfl⟩
  | succ r ih =>
    have hm : a ∈ (RingHom.ker q)^r * (RingHom.ker q)^1 := by
      rw [← pow_add]
      exact ha
    suffices ∃ h : a ∈ adic (RingHom.ker q) (r+1),
        u (term (adic (RingHom.ker q)) (r+1) a h) ∈ piece K n (r+1) from this.choose_spec
    refine Submodule.mul_induction_on hm ?_ ?_
    · intro b hb c hc
      have hh : u (term (adic (RingHom.ker q)) 1 c hc) ∈ piece K n 1 :=
        hl _ (mem_piece.mpr ⟨c,hc,rfl⟩)
      have ht := mul_piece (ih b hb) hh
      rw [← map_mul,term_mul] at ht
      exact ⟨_,ht⟩
    rintro b c ⟨_,hb⟩ ⟨_,hc⟩
    have ht := (piece K n (r+1)).add_mem hb hc
    rw [← map_add,term_add] at ht
    exact ⟨_,ht⟩

theorem ext_linear {u v : Tangent (RingHom.ker q) →ₐ[K] B}
    (h : ∀ x ∈ piece K (RingHom.ker q) 1, u x = v x) : u = v := by
  let P : Subalgebra K (Tangent (RingHom.ker q)) := {
    carrier := {x | u x = v x}
    mul_mem' := fun {x y} hx hy => (map_mul u x y).trans
      ((congrArg₂ (·*·) hx hy).trans (map_mul v x y).symm)
    add_mem' := fun {x y} hx hy => (map_add u x y).trans
      ((congrArg₂ (·+·) hx hy).trans (map_add v x y).symm)
    algebraMap_mem' := fun c => (u.commutes c).trans (v.commutes c).symm }
  exact AlgHom.ext fun x => (show x ∈ P by rw [generated q P h]; trivial)

variable [Algebra.FiniteType K A] [Algebra.FiniteType K B] {p : B →ₐ[K] K}

theorem linear_iso (hq : Regular q) (hp : Regular p)
    (e : piece K (RingHom.ker q) 1 ≃ₗ[K] piece K (RingHom.ker p) 1) :
    ∃! s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p),
      Cone.Preserves s.toAlgHom ∧
      ∀ x : piece K (RingHom.ker q) 1, s x.val = (e x).val := by
  let := (point_rational q).finite_piece 1
  let b := finBasis K (piece K (RingHom.ker q) 1)
  let s := (polynomialIso q b hq).symm.trans (polynomialIso p (b.map e) hp)
  have he : s.toLinearMap.comp (piece K (RingHom.ker q) 1).subtype =
      (piece K (RingHom.ker p) 1).subtype.comp e.toLinearMap := by
    apply b.ext
    intro i
    change s (b i).val = (e (b i)).val
    have hq' : (b i).val = polynomialIso q b hq (X i) := (evaluate_X q b i).symm
    rw [hq',AlgEquiv.trans_apply,AlgEquiv.symm_apply_apply]
    exact (evaluate_X p (b.map e) i).trans (congrArg Subtype.val (b.map_apply e i))
  have hh (x : piece K (RingHom.ker q) 1) : s x.val = (e x).val := LinearMap.congr_fun he x
  refine ⟨s,⟨respects_of_linear ?_,hh⟩,?_⟩
  · intro x hx
    exact (hh ⟨x,hx⟩).symm ▸ (e ⟨x,hx⟩).property
  intro t ht
  have h : t.toAlgHom = s.toAlgHom :=
    ext_linear fun x hx => (ht.2 ⟨x,hx⟩).trans (hh ⟨x,hx⟩).symm
  exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

end
end PhaseTwo.OrbitFieldGradedLocal
