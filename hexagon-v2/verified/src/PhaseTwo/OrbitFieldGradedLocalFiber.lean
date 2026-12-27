import PhaseTwo.OrbitFieldGradedLocalParameter

/-! # Common pointed charts by finite-type fiber products -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

open Algebra.TensorProduct
variable {T U : Type} [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {a : T →ₐ[K] A} {b : T →ₐ[K] B} {l : A →ₐ[K] U} {r : B →ₐ[K] U}

def Glue (a : T →ₐ[K] A) (b : T →ₐ[K] B) (l : A →ₐ[K] U) (r : B →ₐ[K] U) : Prop :=
  l.comp a = r.comp b ∧
    ∀ {D : Type} [CommRing D] [Algebra K D] (p : A →ₐ[K] D) (q : B →ₐ[K] D),
      p.comp a = q.comp b → ∃! u : U →ₐ[K] D, u.comp l = p ∧ u.comp r = q

theorem Glue.swap (h : Glue a b l r) : Glue b a r l := by
  refine ⟨h.1.symm,?_⟩
  intro D _ _ p q e
  obtain ⟨u,hu,hk⟩ := h.2 q p e.symm
  exact ⟨u,hu.symm,fun v hv => hk v hv.symm⟩

theorem glue_exists [Algebra.FiniteType K A] [Algebra.FiniteType K B]
    (a : T →ₐ[K] A) (b : T →ₐ[K] B) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra K C) (_ : Algebra.FiniteType K C)
      (l : A →ₐ[K] C) (r : B →ₐ[K] C), Glue a b l r := by
  let I : Ideal (A ⊗[K] B) := Ideal.span (Set.range fun t => a t ⊗ₜ[K] (1:B) - (1:A) ⊗ₜ[K] b t)
  let C := (A ⊗[K] B) ⧸ I
  let π := Ideal.Quotient.mkₐ K I
  let l := π.comp includeLeft
  let r := π.comp includeRight
  let : Algebra.FiniteType K (A ⊗[K] B) := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType K A) (Algebra.FiniteType.baseChange A)
  refine ⟨C,_,_,inferInstance,l,r,?_,?_⟩
  · apply AlgHom.ext
    intro t
    exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨t,rfl⟩)
  intro D _ _ p q e
  let v := productMap p q
  have hv : I ≤ RingHom.ker v := by
    apply Ideal.span_le.mpr
    rintro _ ⟨t,rfl⟩
    change productMap p q (a t ⊗ₜ[K] (1:B) - (1:A) ⊗ₜ[K] b t) = 0
    rw [map_sub,productMap_apply_tmul,productMap_apply_tmul,map_one,
      map_one,one_mul,mul_one,sub_eq_zero]
    exact DFunLike.congr_fun e t
  let u := Ideal.Quotient.liftₐ I v (fun _ hx => hv hx)
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · apply AlgHom.ext
    intro x
    change productMap p q (x ⊗ₜ[K] (1:B)) = p x
    rw [productMap_apply_tmul,map_one,mul_one]
  · apply AlgHom.ext
    intro y
    change productMap p q ((1:A) ⊗ₜ[K] y) = q y
    rw [productMap_apply_tmul,map_one,one_mul]
  rintro w ⟨hp,hq⟩
  suffices hw : w.comp π = v by
    apply AlgHom.ext
    intro z
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mkₐ_surjective K I z
    exact DFunLike.congr_fun hw x
  apply Algebra.TensorProduct.ext'
  intro x y
  change w (π (x ⊗ₜ[K] y)) = productMap p q _
  rw [productMap_apply_tmul,← hp,← hq]
  change w (π _) = w (π (x ⊗ₜ[K] (1:B))) * w (π ((1:A) ⊗ₜ[K] y))
  rw [← map_mul,← map_mul,tmul_mul_tmul,mul_one,one_mul]

theorem Glue.left (h : Glue a b l r) (u : U →ₐ[K] K) (hb : JetAt b (u.comp r)) :
    JetAt l u := by
  intro D _ _ z hz p hp
  have he : z.comp (p.comp a) = (u.comp r).comp b := by
    rw [← AlgHom.comp_assoc,hp,AlgHom.comp_assoc,h.1,AlgHom.comp_assoc]
  obtain ⟨q,⟨hq,hq'⟩,kq⟩ := hb D z hz _ he
  obtain ⟨v,⟨vl,vr⟩,kv⟩ := h.2 p q hq'.symm
  have hu : z.comp v = u := by
    obtain ⟨_,_,k⟩ := h.2 (u.comp l) (u.comp r) (by rw [AlgHom.comp_assoc,h.1,AlgHom.comp_assoc])
    exact (k _ ⟨by rw [AlgHom.comp_assoc,vl,hp],by rw [AlgHom.comp_assoc,vr,hq]⟩).trans
      (k _ ⟨rfl,rfl⟩).symm
  refine ⟨v,⟨hu,vl⟩,?_⟩
  rintro w ⟨hw,wl⟩
  exact kv _ ⟨wl,kq _ ⟨by rw [← AlgHom.comp_assoc,hw],
    by rw [AlgHom.comp_assoc,← h.1,← AlgHom.comp_assoc,wl]⟩⟩

end
end PhaseTwo.OrbitFieldGradedLocal
