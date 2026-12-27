import CharTwo.GeoBase
import CharTwo.CentralProduct

/-! # Theorem 12.6, passage to the factors

The coordinate rings of the equation schemes are related by their
test points. Tensor products of reduced finite type algebras are
reduced over an algebraically closed field. The distinguished point
gives a retraction to each factor.
-/
namespace PhaseTwo.ManuscriptLate.Product
noncomputable section
open CharTwo CharTwo.AffineGroup
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K A B C : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
  [CommRing C] [Algebra K C]

def Pairing (l : A →ₐ[K] C) (r : B →ₐ[K] C) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (a : A →ₐ[K] R) (b : B →ₐ[K] R),
    ∃! c : C →ₐ[K] R, c.comp l = a ∧ c.comp r = b

theorem pair_reduced [IsAlgClosed K] [Algebra.FiniteType K B]
    {l : A →ₐ[K] C} {r : B →ₐ[K] C} (hp : Pairing l r) (ε : C →ₐ[K] K) :
    IsReduced C ↔ IsReduced A ∧ IsReduced B := by
  constructor
  · intro h
    obtain ⟨u,⟨hu,_⟩,_⟩ := hp (AlgHom.id K A) ((Algebra.ofId K A).comp (ε.comp r))
    obtain ⟨v,⟨_,hv⟩,_⟩ := hp ((Algebra.ofId K B).comp (ε.comp l)) (AlgHom.id K B)
    exact ⟨isReduced_of_injective l
        (Function.LeftInverse.injective (g := u) fun x => DFunLike.congr_fun hu x),
      isReduced_of_injective r
        (Function.LeftInverse.injective (g := v) fun x => DFunLike.congr_fun hv x)⟩
  rintro ⟨ha,hb⟩
  have h : IsReduced (A ⊗[K] B) := by
    apply Geometric.points_reduce
    intro L _ _ _
    exact Geometric.closed_reduce (L := K) (M := L)
      (isReduced_of_injective (Algebra.TensorProduct.lid K B) (Algebra.TensorProduct.lid K B).injective)
  obtain ⟨p,⟨hl,hr⟩,_⟩ := hp (includeLeft : A →ₐ[K] A ⊗[K] B) includeRight
  let q := productMap l r
  have hs : q.comp p = AlgHom.id K C := by
    apply (hp l r).unique _ ⟨rfl,rfl⟩
    rw [AlgHom.comp_assoc,AlgHom.comp_assoc,hl,hr]
    constructor
    · apply AlgHom.ext
      intro a
      change productMap l r (a ⊗ₜ[K] 1) = l a
      rw [productMap_apply_tmul,map_one,mul_one]
    apply AlgHom.ext
    intro b
    change productMap l r (1 ⊗ₜ[K] b) = r b
    rw [productMap_apply_tmul,map_one,one_mul]
  exact isReduced_of_injective p
    (Function.LeftInverse.injective (g := q) fun x => DFunLike.congr_fun hs x)

theorem quotient_pair {l : A →ₐ[K] C} {r : B →ₐ[K] C} (hp : Pairing l r)
    {I : Ideal A} {J : Ideal B} {L : Ideal C}
    (ht : ∀ {R : Type} [CommRing R] [Algebra K R] (p : C →ₐ[K] R),
      L ≤ RingHom.ker p ↔ I ≤ RingHom.ker (p.comp l) ∧ J ≤ RingHom.ker (p.comp r)) :
    ∃ (u : (A ⧸ I) →ₐ[K] (C ⧸ L)) (v : (B ⧸ J) →ₐ[K] (C ⧸ L)), Pairing u v := by
  let q := Ideal.Quotient.mkₐ K L
  have h := (ht q).mp (fun _ h => Ideal.Quotient.eq_zero_iff_mem.mpr h)
  let u := Ideal.Quotient.liftₐ I (q.comp l) (fun _ h' => h.1 h')
  let v := Ideal.Quotient.liftₐ J (q.comp r) (fun _ h' => h.2 h')
  refine ⟨u,v,?_⟩
  intro R _ _ a b
  let α := a.comp (Ideal.Quotient.mkₐ K I)
  let β := b.comp (Ideal.Quotient.mkₐ K J)
  obtain ⟨s,⟨ha,hb⟩,hu⟩ := hp α β
  have hs : L ≤ RingHom.ker s := by
    rw [ht,ha,hb]
    constructor
    · intro x hx
      change a (Ideal.Quotient.mk I x) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
    intro x hx
    change b (Ideal.Quotient.mk J x) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx,map_zero]
  let t := Ideal.Quotient.liftₐ L s (fun _ h' => hs h')
  refine ⟨t,⟨?_,?_⟩,?_⟩
  · exact Ideal.Quotient.algHom_ext K ha
  · exact Ideal.Quotient.algHom_ext K hb
  rintro z ⟨hz,hz'⟩
  apply Ideal.Quotient.algHom_ext K
  exact hu (z.comp q) ⟨congrArg (fun w => w.comp (Ideal.Quotient.mkₐ K I)) hz,
    congrArg (fun w => w.comp (Ideal.Quotient.mkₐ K J)) hz'⟩

end
end PhaseTwo.ManuscriptLate.Product
