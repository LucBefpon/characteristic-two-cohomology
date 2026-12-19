import CharTwo.VertexOrbitOpenBaseChange

/-!
# Descent of coordinates and principal open conditions

The unit test on all modules gives the equalizer by applying it to the
quotient by the image of the base. Applied to quotients by ideals it
also detects when functions generate the unit ideal. These two facts
give effective descent for points of any open union of principal charts.
-/
namespace CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
open Module
open scoped TensorProduct
variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

section
variable [Algebra R S]

theorem Pure.injective (h : Pure R S) : Function.Injective (algebraMap R S) := by
  intro a b he
  apply h R
  rw [TensorProduct.mk_apply,TensorProduct.mk_apply]
  apply (TensorProduct.rid R S).injective
  rw [TensorProduct.rid_tmul,TensorProduct.rid_tmul,Algebra.smul_def,
    Algebra.smul_def,he]

theorem Pure.equalizer (h : Pure R S) (x : S) (he : x ⊗ₜ[R] (1 : S) = (1 : S) ⊗ₜ[R] x) :
    ∃ a : R, algebraMap R S a = x := by
  let M := (Algebra.linearMap R S).range
  have hz : M.mkQ 1 = 0 := (Submodule.Quotient.mk_eq_zero M).mpr ⟨1,map_one (algebraMap R S)⟩
  have hh := congrArg (M.mkQ.lTensor S) he
  rw [LinearMap.lTensor_tmul,LinearMap.lTensor_tmul,hz] at hh
  have hx : M.mkQ x = 0 := h (S ⧸ M) (hh.symm.trans ((TensorProduct.tmul_zero _ _).trans
    (TensorProduct.tmul_zero _ _).symm))
  exact (Submodule.Quotient.mk_eq_zero M).mp hx

theorem Pure.detect_span (h : Pure R S) {U : Set R}
    (hs : Ideal.span (algebraMap R S '' U) = ⊤) : Ideal.span U = ⊤ := by
  let J := Ideal.span U
  let q := Ideal.Quotient.mk J
  have hz (x : S) (hx : x ∈ Ideal.span (algebraMap R S '' U)) :
      x ⊗ₜ[R] q 1 = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      rw [Algebra.algebraMap_eq_smul_one,TensorProduct.smul_tmul,Algebra.smul_def,
        map_one,mul_one]
      have e : algebraMap R (R ⧸ J) a = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ha)
      rw [e,TensorProduct.tmul_zero]
    | zero => rw [TensorProduct.zero_tmul]
    | add _ _ _ _ hx hy => rw [TensorProduct.add_tmul,hx,hy,zero_add]
    | smul b _ _ hx => rw [←TensorProduct.smul_tmul',hx,smul_zero]
  have he := hz 1 (by rw [hs];exact trivial)
  have he' : q 1 = 0 :=
    h (R ⧸ J) (he.trans (TensorProduct.tmul_zero _ _).symm)
  exact (Ideal.eq_top_iff_one _).mpr (Ideal.Quotient.eq_zero_iff_mem.mp he')

end

variable {K B : Type} [Field K] [Algebra K R] [Algebra K S] [CommRing B] [Algebra K B]

def Compatible (i : R →ₐ[K] S) (p : B →ₐ[K] S) : Prop :=
  ∀ {W : Type} [CommRing W] [Algebra K W] (u v : S →ₐ[K] W),
    u.comp i = v.comp i → u.comp p = v.comp p

variable {i : R →ₐ[K] S}

theorem Fppf.injective (hi : Fppf i.toRingHom) : Function.Injective i := by
  let := i.toAlgebra
  have h : Faithful R S := hi.ff
  exact Pure.injective h.pure

theorem Fppf.detect (hi : Fppf i.toRingHom) {p : B →ₐ[K] R} {U : Set B}
    (he : Covers (i.comp p) U) : Covers p U := by
  let := i.toAlgebra
  have h : Faithful R S := hi.ff
  apply Pure.detect_span h.pure
  rw [Set.image_image]
  exact he

theorem Fppf.descend (hi : Fppf i.toRingHom) (p : B →ₐ[K] S) (hp : Compatible i p) :
    ∃! q : B →ₐ[K] R, i.comp q = p := by
  let := i.toAlgebra
  let : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun k => (i.commutes k).symm
  let W := S ⊗[R] S
  let : IsScalarTower K R W := inferInstance
  let u : S →ₐ[K] W :=
    (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := S)).restrictScalars K
  let v : S →ₐ[K] W :=
    (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S)).restrictScalars K
  have hu : u.comp i = v.comp i := by
    apply AlgHom.ext
    intro x
    exact (Algebra.TensorProduct.includeLeft (R := R) (S := R) (A := S) (B := S)).commutes x
      |>.trans (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := S) |>.commutes x).symm
  have h : Faithful R S := hi.ff
  choose q hq using fun x => Pure.equalizer h.pure (p x)
    (DFunLike.congr_fun (hp u v hu) x)
  change ∀ x, i (q x) = p x at hq
  have inj := hi.injective
  let a : B →ₐ[K] R := {
    toFun := q
    map_one' := inj (by rw [hq,map_one,map_one])
    map_zero' := inj (by rw [hq,map_zero,map_zero])
    map_add' := fun x y => inj (by rw [hq,map_add,map_add,hq,hq])
    map_mul' := fun x y => inj (by rw [hq,map_mul,map_mul,hq,hq])
    commutes' := fun k => inj (by rw [hq,p.commutes,i.commutes]) }
  refine ⟨a,AlgHom.ext hq,fun b hb => AlgHom.ext fun x => inj ?_⟩
  exact (DFunLike.congr_fun hb x).trans (hq x).symm

end
end CharTwo.OrbitOpen
