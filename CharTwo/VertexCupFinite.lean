import CharTwo.VertexCupGrading
import CharTwo.BarBasis

/-!
# Finiteness in each degree of the first-kernel cup algebra

Words in a finite basis of the augmentation ideal test a homogeneous
cochain. The same finiteness holds after the change of scalars by
Frobenius over an algebraically closed field.
-/

noncomputable section
namespace CharTwo.Vertex

open Bar
set_option autoImplicit false

section Cochains
variable (K V : Type) [Field K] [NonUnitalRing V] [Module K V]
    [IsScalarTower K V V] [SMulCommClass K V V] [Module.Finite K V]

theorem finite_cohomology (n : ℕ) : Module.Finite K (Bar.degree K V n) := by
  let I := Fin (Module.finrank K V)
  let b := Module.finBasis K V
  let S : Submodule K (Bar.cycles K V) :=
    (Bar.piece K V n).comap (Bar.cycles K V).val.toLinearMap
  let ev : S →ₗ[K] (↥(shortWords I n) → K) := {
    toFun z w := z.val.val (w.val.map b)
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  have he : Function.Injective ev := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    apply Subtype.ext
    apply Subtype.ext
    apply cochain_zero_of_basis b
    intro w
    by_cases h : w.length = n
    · exact congrFun hz ⟨w,mem_shortWords.mpr h.le⟩
    exact mem_piece.mp (show z.val.val ∈ piece K V n from z.property) _ (by simpa using h)
  let := Module.Finite.of_injective ev he
  let f : S →ₗ[K] Bar.degree K V n :=
    ((Bar.cls K V).toLinearMap.comp S.subtype).codRestrict _ fun z =>
      Bar.mem_degree.mpr ⟨z.val,z.property,rfl⟩
  apply Module.Finite.of_surjective f
  intro x
  obtain ⟨z,hz,he⟩ := Bar.mem_degree.mp x.property
  exact ⟨⟨z,hz⟩,Subtype.ext he⟩

end Cochains

variable {K A R : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [CommRing R] [Algebra K R]

theorem finite_untwist [IsAlgClosed K] (V : Submodule K R) [Module.Finite K V] :
    Module.Finite K (Untwist.sub V) := by
  classical
  let e := Module.finBasis K V
  let w (i : Fin (Module.finrank K V)) : Untwist.sub V := ⟨Untwist.of K R (e i).val,(e i).property⟩
  refine ⟨Finset.univ.image w,Submodule.eq_top_iff'.mpr ?_⟩
  intro x
  let z : V := ⟨Untwist.val x.val,x.property⟩
  choose a ha using fun i => IsAlgClosed.exists_pow_nat_eq (e.repr z i) (by decide : 0 < 2)
  have he : ∑ i, a i • w i = x := by
    apply Subtype.ext
    change (Untwist.sub V).subtype (∑ i, a i • w i) = x.val
    rw [map_sum]
    have ht := congrArg (fun v : V => Untwist.of K R (V.subtype v)) (e.sum_repr z)
    rw [map_sum,map_sum] at ht
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) ht
    rw [map_smul,map_smul]
    exact (Untwist.smul_of _ _).trans (by rw [ha i];rfl)
  rw [← he]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))

theorem cup_finite (G : AffineGroup K A) [Algebra.FiniteType K A] (n : ℕ) :
    Module.Finite K (G.Hq n) := by
  let := G.finite_dist
  let e : G.Aug →ₗ[K] G.Dist := {
    toFun := Subtype.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }
  let := Module.Finite.of_injective e Subtype.val_injective
  exact finite_cohomology K G.Aug n

theorem cup_untwist_finite [IsAlgClosed K] (G : AffineGroup K A) [Algebra.FiniteType K A]
    (n : ℕ) : Module.Finite K (Untwist.sub (G.Hq n)) := by
  let := cup_finite G n
  exact finite_untwist _

end CharTwo.Vertex
