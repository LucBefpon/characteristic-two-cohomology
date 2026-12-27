import PhaseTwo.TraceCyclic
import CharTwo.VertexConeNormalize

/-!
# Equivariance of the generating Cartier operator

Units of the reduced homogeneous cone restrict to constants on dilation
lines. Hence units of the cup algebra are scalars. The coefficient cocycle
of any generator is consequently a character, trivial on the center.
-/
namespace PhaseTwo.Trace
open CharTwo CharTwo.AffineGroup CharTwo.Canonical CharTwo.Canonical.Ambient
open CharTwo.Vertex.FRegular
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing R]
    [CommRing S] {G : AffineGroup K A} {C : R →+ R}

theorem change_ring (e : R ≃+* S) (h : Generator C) :
    ∃ D : S →+ S, Generator D ∧ ∀ x, D (e x) = e (C x) := by
  let D : S →+ S := e.toAddEquiv.toAddMonoidHom.comp (C.comp e.symm.toAddEquiv.toAddMonoidHom)
  have hd (x : R) : D (e x) = e (C x) := by
    change e (C (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  obtain ⟨z,hz⟩ := h.onto
  refine ⟨D,⟨?_,⟨e z,by rw [hd,hz,map_one]⟩,?_⟩,hd⟩
  · intro x y
    obtain ⟨x,rfl⟩ := e.surjective x
    obtain ⟨y,rfl⟩ := e.surjective y
    rw [← map_pow,← map_mul,hd,h.linear,hd,map_mul]
  intro f hf
  let g : R →+ R := e.symm.toAddEquiv.toAddMonoidHom.comp (f.comp e.toAddEquiv.toAddMonoidHom)
  have hg : FLinear 1 g := by
    intro x y
    change e.symm (f (e (x^(2^1)*y))) = x*e.symm (f (e y))
    rw [map_mul,map_pow,hf,map_mul,e.symm_apply_apply]
  obtain ⟨a,ha⟩ := h.spans g hg
  refine ⟨e a,fun y => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← map_mul,hd,← ha]
  exact (e.apply_symm_apply _).symm

theorem fixed [Algebra K R] [Nontrivial R] (X : G.AlgebraAction R) (h : Generator C)
    (hu : ∀ a : R, IsUnit a → ∃ c : K, a = algebraMap K R c)
    (hc : CharacterFree G) (hz : CentralTrivial X) (g : G.Point K) (x : R) :
    X.act g (C x) = C (X.act g x) := by
  have twisted (k : G.Point K) : ∃ a, ∀ y, X.act k (C y) = C (a*X.act k y) := by
    let f : R →+ R := (X.act k).toLinearMap.toAddMonoidHom.comp
      (C.comp (X.act k⁻¹).toLinearMap.toAddMonoidHom)
    have hf : FLinear 1 f := by
      intro u v
      change X.act k (C (X.act k⁻¹ (u^(2^1)*v))) = u*X.act k (C (X.act k⁻¹ v))
      rw [map_mul,map_pow,h.linear,map_mul,act_inv_apply]
    obtain ⟨a,ha⟩ := h.spans f hf
    refine ⟨a,fun y => ?_⟩
    have he := ha (X.act k y)
    change X.act k (C (X.act k⁻¹ (X.act k y))) = _ at he
    rwa [← AlgHom.comp_apply,← X.act_mul,inv_mul_cancel,X.act_one,AlgHom.id_apply] at he
  choose a ha using twisted
  have unique (k : G.Point K) (b : R)
      (hb : ∀ y, X.act k (C y) = C (b*X.act k y)) : a k = b := by
    apply h.ext
    intro y
    simpa only [act_inv_apply] using (ha k (X.act k⁻¹ y)).symm.trans (hb (X.act k⁻¹ y))
  have normal (k : G.Point K) (hk : ∀ v, k*v=v*k) : a k = 1 :=
    unique k 1 fun y => by rw [hz k hk,hz k hk,one_mul]
  have h1 : a 1 = 1 := normal 1 (by simp)
  have hmul (i j : G.Point K) : a (i*j) = a i * X.act i (a j) :=
    unique _ _ fun y => by
      rw [X.act_mul,AlgHom.comp_apply,ha,ha,map_mul (X.act i),mul_assoc,AlgHom.comp_apply]
  have units (k : G.Point K) : IsUnit (a k) := by
    exact isUnit_iff_exists_inv.mpr ⟨X.act k (a k⁻¹),by rw [← hmul,mul_inv_cancel,h1]⟩
  choose c he using fun k => hu (a k) (units k)
  have hin := (algebraMap K R).injective
  let χ : G.Point K →* K :=
    { toFun := c
      map_one' := hin (by rw [← he,h1,map_one])
      map_mul' := fun i j => hin (by rw [← he,hmul,he,he,AlgHom.commutes,map_mul]) }
  have trivial (k : G.Point K) (hk : ∀ v, k*v=v*k) : χ k = 1 :=
    hin (by change algebraMap K R (c k) = _; rw [← he,normal k hk,map_one])
  have heq : c g = 1 := hc χ trivial g
  rw [ha,he,heq,map_one,one_mul]

open Polynomial
theorem no_zero_constant [IsAlgClosed K] {p : K[X]} (h : ∀ t, p.eval t ≠ 0) (a b : K) :
    p.eval a = p.eval b := by
  have he : p.degree = 0 := by
    by_contra hh
    obtain ⟨t,ht⟩ := IsAlgClosed.exists_root p hh
    exact h t ht
  rw [eq_C_of_natDegree_eq_zero (natDegree_eq_zero_iff_degree_le_zero.mpr he.le),eval_C,eval_C]

open CharTwo.Vertex
theorem cone_unit [IsAlgClosed K] {ι : Type} [Fintype ι] {D : Differential K (Poly ι K)}
    (h : Quadratic D) (a : D.Cone) (ha : IsUnit a) :
    ∃ c : K, a = algebraMap K D.Cone c := by
  let := D.cone_reduced
  let : Algebra.FiniteType K D.Cone := Algebra.FiniteType.of_surjective _ D.restrict_surjective
  obtain ⟨p,rfl⟩ := D.restrict_surjective a
  refine ⟨MvPolynomial.aeval (R := K) (0 : ι → K) p,sub_eq_zero.mp ?_⟩
  apply IsNilpotent.eq_zero
  apply (vanishes_iff_radical K ⊥ _).mp
  intro f _
  obtain ⟨x,hx,rfl⟩ := cone_character f
  rw [map_sub,AlgHom.commutes,Algebra.algebraMap_self_apply,coneEval_restrict,sub_eq_zero]
  let q := MvPolynomial.aeval (R := K) (fun i => C (x i) * X) p
  have he (t : K) : q.eval t = MvPolynomial.aeval (R := K) (t • x) p := by
    have e : (aeval t).comp (MvPolynomial.aeval (R := K) (fun i => C (x i)*X)) =
        MvPolynomial.aeval (R := K) (t • x) := by
      apply MvPolynomial.algHom_ext
      intro i
      rw [AlgHom.comp_apply,MvPolynomial.aeval_X,map_mul,aeval_C,aeval_X,MvPolynomial.aeval_X,
        Pi.smul_apply,smul_eq_mul,mul_comm,Algebra.algebraMap_self_apply]
    exact (congrFun (coe_aeval_eq_eval t) q).symm.trans (DFunLike.congr_fun e p)
  have hu (t : K) : q.eval t ≠ 0 := by
    rw [he,← coneEval_restrict (hx.smul h t)]
    exact (ha.map _).ne_zero
  simpa only [he,one_smul,zero_smul] using no_zero_constant hu 1 0

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]

theorem cup_unit [IsDomain G.H] (x : G.H) (h : IsUnit x) :
    ∃ c : K, x = algebraMap K G.H c := by
  obtain ⟨c,hc⟩ := cone_unit G.model.quadratic (G.evalH x) (h.map G.evalH)
  exact ⟨c,G.evalH_injective_iff.mpr inferInstance (by rw [hc,AlgHom.commutes])⟩

theorem invariant_cup (red : G.Reductive) {F : G.Flag} (d : F.Data) :
    ∃ C : G.H →+ G.H, Generator C ∧
      ∀ (g : G.Point K) (x : G.H), G.cupAction.act g (C x) = C (G.cupAction.act g x) := by
  let := (d.cup_normalization red).2
  obtain ⟨T,h⟩ := cup red d
  obtain ⟨hc,hz⟩ := d.adjoint_characters red
  exact ⟨T,h,fixed _ h cup_unit hc hz⟩

end
end PhaseTwo.Trace
