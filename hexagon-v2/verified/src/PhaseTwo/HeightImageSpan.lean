import PhaseTwo.HeightImageComponents
import PhaseTwo.HeightImageRead

/-! # The comparison with a ground ring spans the entire geometric Cartan algebra -/

namespace PhaseTwo.HeightImage
noncomputable section
open CharTwo CharTwo.Lattice CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AstraSprint.Levi CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.HeightLevi
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {H : AffineGroup K A} {G : AffineGroup K B} {F : H.Flag} {P : G.Flag}
    {ι : H.Hom G} {e : F.P ≃ₗ[ℤ] P.P}

open HeightGraded HeightField FrobeniusAction

def retainedSpace [IsAlgClosed K] (d : F.Data) (u : P.Data) (e : F.P ≃ₗ[ℤ] P.P) :
    Submodule K d.Cartan where
  carrier := {z | Supported u e z}
  zero_mem' _ _ := rfl
  add_mem' hx hy i hi := by
    rw [Subalgebra.coe_add,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,hx i hi,hy i hi,add_zero]
  smul_mem' c x hx i hi := by
    rw [Subalgebra.coe_smul,AddMonoidAlgebra.coeff_smul,Finsupp.smul_apply,hx i hi,smul_zero]

variable {L : Type} [Field L] [Algebra K L] [CharP L 2] [IsAlgClosed L]
    {R C : Type} [CommRing R] [Algebra K R] [CommRing C] [Algebra L C]
    {U : Increasing K R} {V : Increasing L C} {j : R →+* C}
    {B' : Type} [CommRing B'] [Algebra L B'] {G' : AffineGroup L B'}
    {P' : G'.Flag} {d : P'.Data} {X : G'.AlgebraAction (Untwist L C)}
    (b : Base U V j) (h : ∀ m, (d.heightFiltration X).space m = Untwist.sub (V.space m))
    (E : d.HeightIso X)

omit [Field L] [CharP L 2] [IsAlgClosed L] in
theorem untwist_sum {I T : Type} [CommRing T] (s : Finset I) (g : I → T) :
    Untwist.of L T (∑ i ∈ s, g i) = ∑ i ∈ s, Untwist.of L T (g i) :=
  map_sum (Untwist.of L T) g s

theorem read_spans (S : Submodule L d.Cartan) (hn : ∀ z, read b h E z ∈ S) (x : d.Cartan) :
    x ∈ S := by
  obtain ⟨y,rfl⟩ := E.equiv.surjective x
  obtain ⟨y,rfl⟩ := (grEquiv h).surjective y
  obtain ⟨y,rfl⟩ := (Untwist.of L V.Gr).surjective y
  obtain ⟨s,hs⟩ := b.extends_theta.expand y
  rw [← hs,untwist_sum,map_sum,map_sum]
  apply S.sum_mem
  intro i _
  obtain ⟨c,hc⟩ := IsAlgClosed.exists_pow_nat_eq (Scalar.basis K L i) (by decide : (0:ℕ) < 2)
  rw [← hc,← Untwist.smul_of,map_smul,map_smul]
  exact S.smul_mem _ (hn _)

variable {A' : Type} [CommRing A'] [Algebra L A'] {H' : AffineGroup L A'}
    [Algebra.FiniteType L A'] [Algebra.FiniteType L B']
    {F' : H'.Flag} {u : F'.Data} {ι' : G'.Hom H'} {w : P'.P ≃ₗ[ℤ] F'.P}

theorem read_surjective_iff {T : Type} [CommRing T] [Algebra K T] (red : G'.Reductive)
    (red' : H'.Reductive) (hi : ι'.ClosedImmersion) (ht : Matches ι' w)
    (f : T →ₐ[K] U.Gr)
    (hf : ∀ z, z ∈ f.range ↔ Supported u w (read b h E z)) :
    Function.Surjective f ↔ WholeComponents d u w := by
  rw [← supported_all_iff red red' hi ht]
  refine ⟨fun hs => ?_,fun hs z => (hf z).mpr (hs _)⟩
  exact read_spans b h E (retainedSpace d u w) (fun z => (hf z).mp (hs z))


end
end PhaseTwo.HeightImage
