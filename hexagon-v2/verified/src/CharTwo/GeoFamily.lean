import CharTwo.GeoMove

/-!
# Independent parameters in the cascade

The product has its own scale for every cascade root. Over a reduced
coefficient algebra of finite type we check its invariance under
inversion by evaluating at all field points. Specialization of this
family will also be used for nonreduced algebras.
-/
namespace CharTwo.Geometric
noncomputable section
set_option autoImplicit false
open AffineGroup AffineGroup.Point
open scoped TensorProduct
variable {K A R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R] {G : AffineGroup K A}


open Polynomial CharTwo.Lattice
variable {F : G.Flag} {d : F.Data} {a : F.P} {P Q : G.Point R[X]} {n : ℕ}


variable {S : Type} [CommRing S] [Algebra K S]

theorem rescale_extends (f : S →ₐ[K] R) (q : G.Point K[X]) (c : S) :
    Point.extend (mapAlgHom f) (rescale q c) = rescale q (f c) := by
  have he : (mapAlgHom f).comp (aeval (C c * X) : K[X] →ₐ[K] S[X]) =
      aeval (C (f c) * X) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,aeval_X,aeval_X]
    change Polynomial.map f.toRingHom _ = _
    rw [Polynomial.map_mul,map_C,map_X]
    rfl
  apply Point.ext
  exact AlgHom.ext fun b => DFunLike.congr_fun he (q.eval b)

theorem constant_extends (f : S →ₐ[K] R) (x : G.Point S) :
    Point.extend (mapAlgHom f) (constant x) = constant (Point.extend f x) :=
  Point.ext (AlgHom.ext fun _ => map_C f.toRingHom)

theorem rescale_at (q : G.Point K[X]) (c x : K) :
    specializeAt x (rescale q c) = specializeAt (c*x) q := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [specializeAt_eval,rescale_eval,specializeAt_eval,eval_comp,eval_mul,eval_C,eval_X,
    Algebra.algebraMap_self,map_id]

variable [IsAlgClosed K]

theorem path_criterion [IsReduced R] [Algebra.FiniteType K R]
    (h : ∀ f : R →ₐ[K] K, Point.extend (mapAlgHom f) P = Point.extend (mapAlgHom f) Q) :
    P = Q := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro i
  apply sub_eq_zero.mp
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ _).mp
  intro f _
  rw [map_sub]
  apply sub_eq_zero.mpr
  have he := congrArg (fun p : G.Point K[X] => (p.eval b).coeff i) (h f)
  change (Polynomial.map f.toRingHom _).coeff i = (Polynomial.map f.toRingHom _).coeff i at he
  rw [coeff_map,coeff_map] at he
  exact he

variable (p : d.RootGroups)

def family (z : d.cascade → R) : G.Point R[X] :=
  (d.order.map fun i => rescale (p.member i).minus.path (z i)).prod

theorem family_extends (f : S →ₐ[K] R) (z : d.cascade → S) :
    Point.extend (mapAlgHom f) (family p z) = family p (f ∘ z) := by
  simp only [family,map_list_prod,List.map_map,Function.comp_def,rescale_extends]

theorem family_zero (z : d.cascade → R) : Point.extend (atZero K) (family p z) = 1 := by
  simp [family,map_list_prod,Function.comp_def,rescale_zero,Flag.Parameter.path_at,Flag.Parameter.zero]

theorem family_at (z : d.cascade → K) (x : K) :
    specializeAt x (family p z) = (d.order.map fun i => (p.member i).minus.u (z i*x)).prod := by
  simp only [family,map_list_prod,List.map_map,Function.comp_def,rescale_at,Flag.Parameter.path_at]

variable [CharP K 2]

theorem family_inv [IsReduced R] [Algebra.FiniteType K R] (h : p.Strong) (z : d.cascade → R) :
    (family p z)⁻¹ = family p z := by
  apply path_criterion
  intro f
  rw [map_inv,family_extends]
  apply polynomial_ext
  intro x
  rw [map_inv,family_at]
  exact OrderedProduct.inverse (d.ordered_nodup d.ordered)
    (fun i j hij => h.mm i j hij _ _) (fun i => (p.member i).minus.involution _)

def conjugated (z : d.cascade → R) (x : G.Point R) : G.Point R[X] :=
  constant x * family p z * (constant x)⁻¹

omit [CharP K 2] in
theorem conjugated_extends (f : S →ₐ[K] R) (z : d.cascade → S) (x : G.Point S) :
    Point.extend (mapAlgHom f) (conjugated p z x) = conjugated p (f ∘ z) (Point.extend f x) := by
  rw [conjugated,conjugated,map_mul,map_mul,map_inv,constant_extends,family_extends]

def arc [IsReduced R] [Algebra.FiniteType K R] (h : p.Strong) (z : d.cascade → R)
    (x : G.Point R) : G.Arc R where
  family := (conjugated p z x).eval
  invariant b := by
    have he : (conjugated p z x)⁻¹ = conjugated p z x := by
      rw [conjugated,mul_inv_rev,inv_inv,mul_inv_rev,family_inv p h,mul_assoc]
    exact congrArg (fun t : G.Point R[X] => t.eval b) he
  center b hb := by
    rw [coeff_zero_eq_eval_zero,← atZero_apply (K := K),← extend_eval,conjugated,map_mul,
      map_mul,map_inv,constant_zero,family_zero,mul_one,mul_inv_cancel,one_eval,
      (G.mem_m _).mp hb,map_zero]

omit [CharP K 2] [IsAlgClosed K] in
/-- Evaluation on independent parameter coordinates and a group point. -/
def coefficients {ι : Type} (z : ι → R) (x : G.Point R) : MvPolynomial ι A →ₐ[K] R where
  __ := MvPolynomial.eval₂Hom x.eval.toRingHom z
  commutes' k := by
    change (MvPolynomial.eval₂Hom x.eval.toRingHom z) _ = _
    rw [MvPolynomial.algebraMap_apply,MvPolynomial.eval₂Hom_C]
    exact x.eval.commutes k

omit [CharP K 2] [IsAlgClosed K] in
def groupVariable (G : AffineGroup K A) (ι : Type) : G.Point (MvPolynomial ι A) :=
  ⟨IsScalarTower.toAlgHom K A _⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem coefficients_x {ι : Type} (z : ι → R) (x : G.Point R) :
    Point.extend (coefficients z x) (groupVariable G ι) = x := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  exact MvPolynomial.eval₂Hom_C x.eval.toRingHom z b

omit [CharP K 2] [IsAlgClosed K] in
theorem coefficients_z {ι : Type} (z : ι → R) (x : G.Point R) :
    coefficients z x ∘ MvPolynomial.X = z :=
  funext fun _ => MvPolynomial.eval₂Hom_X' x.eval.toRingHom z _

variable [IsDomain A] [Algebra.FiniteType K A]

theorem specialize_family (h : p.Strong) (z : d.cascade → R) (x : G.Point R) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra K S) (_ : IsReduced S) (b : G.Arc S)
      (u : S →ₐ[K] R), ∀ a : A, mapAlgHom u (b.family a) = (conjugated p z x).eval a := by
  let S := MvPolynomial d.cascade A
  let : Algebra.FiniteType K S := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  refine ⟨S,inferInstance,inferInstance,inferInstance,arc p h MvPolynomial.X
    (groupVariable G d.cascade),coefficients z x,fun a => ?_⟩
  have he := conjugated_extends p (coefficients z x) MvPolynomial.X (groupVariable G d.cascade)
  rw [coefficients_z,coefficients_x] at he
  exact congrArg (fun t : G.Point R[X] => t.eval a) he

end
end CharTwo.Geometric
