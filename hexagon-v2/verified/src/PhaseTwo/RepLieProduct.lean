import PhaseTwo.RepLieTransfer

/-!
# Polynomial coordinates on a product of the nullcone and affine space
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


abbrev coneProd (G : AffineGroup K A) (n : ℕ) := MvPolynomial (Fin n) G.Cone

def coneProdVec (z : coneProd G n →ₐ[K] K) : G.lie × U :=
  (coordVec G.lieBasis ((z.comp (IsScalarTower.toAlgHom K G.Cone _)).comp G.polyD.restrict),
    b.equivFun.symm (fun i => z (X i)))

theorem coneProd_fst (z : coneProd G n →ₐ[K] K) (i : G.Index) :
    G.lieBasis.coord i (coneProdVec G b z).1 = z (C (G.polyD.restrict (X i))) :=
  coordVec_coord G.lieBasis _ _

theorem coneProd_snd (z : coneProd G n →ₐ[K] K) (i : Fin n) :
    b.coord i (coneProdVec G b z).2 = z (X i) :=
  congrFun (b.equivFun.apply_symm_apply _) i

theorem coneProd_sq (z : coneProd G n →ₐ[K] K) :
    G.rsq (coneProdVec G b z).1 = 0 := by
  apply (cone_factor _).mp
  exact ⟨z.comp (IsScalarTower.toAlgHom K G.Cone _),(atVec_coordVec _ _).symm⟩

theorem coneProd_range {a : G.lie × U} (ha : G.rsq a.1 = 0) :
    ∃ z, coneProdVec G b z = a := by
  let j (i : Fin n) := algebraMap K G.Cone (b.coord i a.2)
  let t := coneEval a.1 ha
  let z : coneProd G n →ₐ[K] K := t.comp ((MvPolynomial.aeval (R := G.Cone) j).restrictScalars K)
  refine ⟨z,Prod.ext ?_ ?_⟩
  · apply G.lieBasis.equivFun.injective
    funext i
    change G.lieBasis.coord i (coneProdVec G b z).1 = G.lieBasis.coord i a.1
    rw [coneProd_fst]
    change t (MvPolynomial.aeval j (C _)) = _
    rw [aeval_C,Algebra.algebraMap_self_apply]
    exact atVec_X G.lieBasis a.1 i
  apply b.equivFun.injective
  funext i
  change b.coord i (coneProdVec G b z).2 = b.coord i a.2
  rw [coneProd_snd]
  change t (MvPolynomial.aeval (R := G.Cone) j (X i)) = _
  rw [aeval_X]
  exact (t.commutes _).trans (Algebra.algebraMap_self_apply _)

def coneProdOrigin : coneProd G n →ₐ[K] K := origin (coneEval 0 G.local_rsq_zero) n

theorem coneProd_origin : coneProdVec G b (coneProdOrigin G) = 0 := by
  apply Prod.ext
  · apply G.lieBasis.equivFun.injective
    funext i
    change G.lieBasis.coord i (coneProdVec G b (coneProdOrigin G)).1 = G.lieBasis.coord i 0
    rw [coneProd_fst]
    change coneEval 0 G.local_rsq_zero
      (MvPolynomial.aeval (R := G.Cone) (0 : Fin n → G.Cone) (C _)) = _
    rw [aeval_C,Algebra.algebraMap_self_apply]
    exact atVec_X G.lieBasis 0 i
  apply b.equivFun.injective
  funext i
  change b.coord i (coneProdVec G b (coneProdOrigin G)).2 = b.coord i 0
  rw [coneProd_snd,map_zero]
  change coneEval 0 G.local_rsq_zero
    (MvPolynomial.aeval (R := G.Cone) (0 : Fin n → G.Cone) (X i)) = 0
  rw [aeval_X]
  exact map_zero _

theorem coneProd_reg : Reg (coneProdVec G b) := by
  let := G.finite_lie
  let := Module.Finite.of_basis b
  have h₁ : Reg (fun z => (coneProdVec G b z).1) :=
    Reg.of_coords G.lieBasis fun i => ⟨_,fun z => (coneProd_fst G b z i).symm⟩
  have h₂ : Reg (fun z => (coneProdVec G b z).2) :=
    Reg.of_coords b fun i => ⟨_,fun z => (coneProd_snd G b z i).symm⟩
  have h := (h₁.lin (LinearMap.inl K G.lie U)).add (h₂.lin (LinearMap.inr K G.lie U))
  convert h using 1
  funext z
  simp only [LinearMap.inl_apply,LinearMap.inr_apply,Prod.mk_add_mk,add_zero,zero_add]


end PhaseTwo.Rep
