import PhaseTwo.RepLieProduct

/-!
# A polynomial presentation of the source product
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K R S A B : Type} [Field K] [CommRing R] [CommRing S]
    [CommRing A] [CommRing B] [Algebra K R] [Algebra K S] [Algebra K A] [Algebra K B]
open CharTwo.AffineGroup.OrbitRank Module
variable {U V W : Type} [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W]
    {ι : Type} {x : R →ₐ[K] K} {v : ι → tangentSpace x}
    {f g : (R →ₐ[K] K) → V} {df dg : ι → V}

open CharTwo.AffineGroup CharTwo.Local
variable [CharP K 2] [Algebra.FiniteType K A] {G : AffineGroup K A}
    {y : G.lie} {hy : G.rsq y = 0}

open MvPolynomial
variable {n : ℕ} (G : AffineGroup K A) (b : Basis (Fin n) K U)


variable [IsAlgClosed K] {I : Type} [Fintype I] (c : Basis I K V)

omit [IsAlgClosed K] in
theorem coneProd_finite : Algebra.FiniteType K (coneProd G n) := by
  have ht : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  exact ht.trans (inferInstance : Algebra.FiniteType G.Cone (coneProd G n))


omit [CharP K 2] [Fintype I] in
theorem mv_reduced [IsReduced R] [Algebra.FiniteType K R] :
    IsReduced (MvPolynomial I R) := by
  constructor
  intro p hp
  apply MvPolynomial.ext
  intro d
  change p.coeff d = 0
  apply IsNilpotent.eq_zero
  apply (Vertex.vanishes_iff_radical K ⊥ _).mp
  intro v _
  have hz := (hp.map (MvPolynomial.map v.toRingHom)).eq_zero
  have he := congrArg (fun q : MvPolynomial I K => q.coeff d) hz
  rw [MvPolynomial.coeff_map] at he
  exact he

theorem coneProd_reduced : IsReduced (coneProd G n) := by
  let := G.polyD.cone_reduced
  let : Algebra.FiniteType K G.Cone :=
    Algebra.FiniteType.of_surjective _ G.polyD.restrict_surjective
  exact mv_reduced (K := K)

theorem coneProd_surj {q : MvPolynomial I K →ₐ[K] coneProd G n} (L : V →ₗ[K] G.lie × U)
    (h : ∀ z, L (coordVec c (z.comp q)) = coneProdVec G b z) : Function.Surjective q := by
  let := coneProd_finite (n := n) G
  let := coneProd_reduced (n := n) G
  have hr := (coordVec_dAt c (id : tangentSpace (atVec c 0) → tangentSpace (atVec c 0))).reg
  have test (a : coneProd G n) (l : (G.lie × U) →ₗ[K] K)
      (ha : ∀ z, l (coneProdVec G b z) = z a) : a ∈ q.range := by
    obtain ⟨p,hp⟩ := hr (l.comp L)
    refine ⟨p,sub_eq_zero.mp ?_⟩
    apply IsNilpotent.eq_zero
    apply (Vertex.vanishes_iff_radical K ⊥ _).mp
    intro z _
    rw [map_sub,sub_eq_zero]
    change (z.comp q) p = _
    rw [hp,LinearMap.comp_apply,h,ha]
  have hx (i : Fin n) : X i ∈ q.range :=
    test _ ((b.coord i).comp (LinearMap.snd K _ _)) (fun z => coneProd_snd G b z i)
  have hc (i : G.Index) : C (G.polyD.restrict (X i)) ∈ q.range :=
    test _ ((G.lieBasis.coord i).comp (LinearMap.fst K _ _)) (fun z => coneProd_fst G b z i)
  have ha (a : G.Cone) : C a ∈ q.range := by
    obtain ⟨p,rfl⟩ := G.polyD.restrict_surjective a
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [C_eq_algebraMap K,C_eq_algebraMap,G.polyD.restrict.commutes,
        ← IsScalarTower.algebraMap_apply]
      exact q.range.algebraMap_mem a
    | add p r hp hr => rw [map_add,map_add]; exact q.range.add_mem hp hr
    | mul_X p i hp => rw [map_mul,map_mul]; exact q.range.mul_mem hp (hc i)
  intro a
  change a ∈ q.range
  induction a using MvPolynomial.induction_on with
  | C a => exact ha a
  | add p r hp hr => exact q.range.add_mem hp hr
  | mul_X p i hp => exact q.range.mul_mem hp (hx i)

theorem coneProd_presentation (j : (G.lie × U) →ₗ[K] V) (L : V →ₗ[K] G.lie × U)
    (h : ∀ z, G.rsq z.1 = 0 → L (j z) = z) :
    ∃ q : MvPolynomial I K →ₐ[K] coneProd G n, Function.Surjective q ∧
      ∀ z, coordVec c (z.comp q) = j (coneProdVec G b z) := by
  choose p hp using fun i => ((coneProd_reg G b).lin j) (c.coord i)
  let q : MvPolynomial I K →ₐ[K] coneProd G n := aeval p
  have hq (z : coneProd G n →ₐ[K] K) : coordVec c (z.comp q) = j (coneProdVec G b z) := by
    apply c.equivFun.injective
    funext i
    change c.coord i (coordVec c (z.comp q)) = c.coord i _
    rw [coordVec_coord,AlgHom.comp_apply,show q (X i) = p i from aeval_X _ _,hp]
  exact ⟨q,coneProd_surj G b c L (fun z => by rw [hq,h _ (coneProd_sq G b z)]),hq⟩


end PhaseTwo.Rep
