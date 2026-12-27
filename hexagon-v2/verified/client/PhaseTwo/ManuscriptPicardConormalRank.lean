import PhaseTwo.ManuscriptPicardConormal

/-! # Dimension of the conormal space in a polynomial presentation -/

noncomputable section
namespace PhaseTwo.ManuscriptPicard.Unipotent

open Polynomial
open scoped Classical Polynomial TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 180000
set_option synthInstance.maxHeartbeats 35000
namespace Depth

open CharTwo CharTwo.AffineGroup.OrbitRank PhaseTwo.Rep
variable {K R A V : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {n r : ℕ}

theorem Leibniz.restrict {x : R →ₐ[K] K} {d : R →ₗ[K] V} (hd : Leibniz x d) :
    Leibniz x d.rangeRestrict := by
  intro a b
  exact Subtype.ext (hd a b)

theorem Leibniz.one {x : R →ₐ[K] K} {d : R →ₗ[K] V} (hd : Leibniz x d) :
    d 1 = 0 := by
  have h := hd 1 1
  rw [mul_one,map_one x,one_smul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem Leibniz.finite {x : Poly (Fin n) K →ₐ[K] K} {d : Poly (Fin n) K →ₗ[K] V}
    (hd : Leibniz x d) : Module.Finite K d.range := by
  let s := Set.range (fun i : Fin n => d (MvPolynomial.X i))
  apply Module.Finite.of_fg
  refine Submodule.fg_def.mpr ⟨s,Set.finite_range _,le_antisymm ?_ ?_⟩
  · exact Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact LinearMap.mem_range_self _ _)
  rintro _ ⟨a,rfl⟩
  induction a using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.C_eq_algebraMap,Algebra.algebraMap_eq_smul_one,map_smul,hd.one,smul_zero]
    exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | mul_X a i ha =>
    rw [hd]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_range_self i))) (Submodule.smul_mem _ _ ha)

theorem Leibniz.pair {x : A →ₐ[K] K} {q : R →ₐ[K] A} {d : R →ₗ[K] V}
    (hd : Leibniz (x.comp q) d) (u : Module.Dual K V) (v : tangentSpace x) :
    u.comp d + v.val.comp q.toLinearMap ∈ tangentSpace (x.comp q) := by
  intro a b
  simp only [LinearMap.add_apply,LinearMap.comp_apply,hd a b,map_add,map_smul,
    AlgHom.toLinearMap_apply,map_mul,AlgHom.comp_apply,smul_eq_mul]
  rw [v.property]
  ring

theorem Leibniz.dim {x : A →ₐ[K] K} {q : Poly (Fin n) K →ₐ[K] A}
    {d : Poly (Fin n) K →ₗ[K] V} (hd : Leibniz (x.comp q) d) (hq : Function.Surjective q)
    (hs : ∀ u ∈ d.range, ∃ a ∈ RingHom.ker q, d a = u) :
    Module.finrank K d.range + Module.finrank K (tangentSpace x) ≤ n := by
  let := Algebra.FiniteType.of_surjective q hq
  let := OrbitFieldGradedLocal.finite_tangent x
  let := hd.finite
  let : Module.Free K d.range := Module.Free.of_divisionRing K d.range
  let : Module.Free K (tangentSpace x) := Module.Free.of_divisionRing K (tangentSpace x)
  let F : Module.Dual K d.range × tangentSpace x →ₗ[K] (Fin n → K) :=
    { toFun := fun z i => z.1 (d.rangeRestrict (MvPolynomial.X i)) + z.2.val (q (MvPolynomial.X i))
      map_add' := by
        intro a b
        funext i
        simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,LinearMap.add_apply,Pi.add_apply]
        abel
      map_smul' := by
        intro c a
        funext i
        simp [mul_add] }
  have hzero : ∀ z, F z = 0 → z = 0 := by
    rintro ⟨u,v⟩ h
    let D : tangentSpace (x.comp q) := ⟨_,hd.restrict.pair u v⟩
    have hz (a : Poly (Fin n) K) : D.val a = 0 := by
      induction a using MvPolynomial.induction_on with
      | C c => rw [MvPolynomial.C_eq_algebraMap,tangent_scalar]
      | add a b ha hb => rw [map_add,ha,hb,zero_add]
      | mul_X a i ha =>
        have hx : D.val (MvPolynomial.X i) = 0 := congrFun h i
        rw [D.property,ha,hx,mul_zero,mul_zero,zero_add]
    have hu : u = 0 := by
      apply LinearMap.ext
      intro w
      obtain ⟨a,ha,he⟩ := hs _ w.property
      have hh : u (d.rangeRestrict a) + v.val (q a) = 0 := hz a
      rw [show q a = 0 from ha,map_zero,add_zero,show d.rangeRestrict a = w from Subtype.ext he] at hh
      exact hh
    refine Prod.ext hu (Subtype.ext (LinearMap.ext fun b => ?_))
    obtain ⟨a,rfl⟩ := hq b
    change v.val (q a) = 0
    have hh : u (d.rangeRestrict a) + v.val (q a) = 0 := hz a
    simpa only [hu,LinearMap.zero_apply,zero_add] using hh
  have hi : Function.Injective F := by
    intro u v h
    apply sub_eq_zero.mp
    apply hzero
    apply add_right_cancel (b := F v)
    rw [←map_add,sub_add_cancel,h,zero_add]
  simpa only [Module.finrank_prod,Subspace.dual_finrank_eq,Module.finrank_pi,Fintype.card_fin]
    using LinearMap.finrank_le_finrank_of_injective hi

end Depth

end PhaseTwo.ManuscriptPicard.Unipotent
