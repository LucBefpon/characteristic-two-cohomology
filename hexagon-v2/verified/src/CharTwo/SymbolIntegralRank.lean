import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Independence after saturated reduction at two

Suppose integral functions are detected in characteristic two by a family
of scalar coordinates with integral values, such as coefficients after
restriction to the split big cell. If reduction has kernel twice a finite
free lattice then the reduced lattice basis is linearly independent over
every field of characteristic two. Scalar functionals to the prime field
handle arbitrary coefficients in the larger field.
-/
namespace CharTwo.Symbol.Integral
noncomputable section
set_option autoImplicit false

variable {K L A J ι : Type} [Field K] [CharP K 2] [AddCommGroup L]
  [AddCommGroup A] [Module K A]
  (red : L →ₗ[ℤ] A) (sat : ∀ x, red x = 0 → ∃ y, x = y+y)
  (coord : A →ₗ[K] (ι → K)) (hc : Function.Injective coord)
  (int : ∀ x i, ∃ n : ℤ, coord (red x) i = n)

include sat in
theorem even [Fintype J] (b : Module.Basis J ℤ L) (z : J → ℤ)
    (hz : ∑ j, z j • red (b j) = 0) (i : J) : (z i : ZMod 2) = 0 := by
  classical
  obtain ⟨y,hy⟩ := sat (∑ j, z j • b j) (by simp only [map_sum,map_zsmul,hz])
  have h := congrArg (b.coord i) hy
  rw [map_sum,Finset.sum_eq_single i,map_smul,Module.Basis.coord_apply,Module.Basis.repr_self_apply,
    ite_eq_left rfl,smul_eq_mul,mul_one,map_add] at h
  · exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) 2).mpr ⟨_,h.trans (two_mul _).symm⟩
  · intro j _ hji
    rw [map_smul,Module.Basis.coord_apply,Module.Basis.repr_self_apply,ite_eq_right hji,smul_zero]
  · exact fun h => (h (Finset.mem_univ _)).elim

include hc int in
theorem descend_relation [Fintype J] (v : J → L) (k : J → K)
    (hk : ∑ j, k j • red (v j) = 0) (f : K →+ ZMod 2)
    (z : J → ℤ) (hz : ∀ j, (z j : ZMod 2) = f (k j)) : ∑ j, z j • red (v j) = 0 := by
  apply hc
  funext i
  have hi := congrArg (fun x => coord x i) hk
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,map_zero,Pi.zero_apply] at hi
  have he := congrArg (ZMod.castHom (dvd_refl 2) K) (congrArg f hi)
  simp only [map_sum,map_zero] at he
  simp only [map_sum,map_zsmul,Finset.sum_apply,Pi.smul_apply,map_zero,Pi.zero_apply]
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) he
  obtain ⟨n,hn⟩ := int (v j) i
  rw [hn,mul_comm,← zsmul_eq_mul,map_zsmul,← hz,map_zsmul,map_intCast,zsmul_eq_mul,
    zsmul_eq_mul,mul_comm]

include sat hc int in
theorem independent [Fintype J] (b : Module.Basis J ℤ L) :
    LinearIndependent K (fun j => red (b j)) := by
  let : Algebra (ZMod 2) K := (ZMod.castHom (dvd_refl 2) K).toAlgebra
  apply Fintype.linearIndependent_iff.mpr
  intro k hk i
  apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
  intro f
  choose z hz using fun j => ZMod.intCast_surjective (f (k j))
  have hr := descend_relation red coord hc int b k hk f.toAddMonoidHom z hz
  exact (hz i).symm.trans (even red sat b z hr i)

include sat hc int in
theorem rank [Module.Finite ℤ L] [Module.Free ℤ L] (U : Submodule K A) [Module.Finite K U]
    (hu : ∀ x, red x ∈ U) : Module.finrank ℤ L ≤ Module.finrank K U := by
  let b := Module.finBasis ℤ L
  let f (i : Fin (Module.finrank ℤ L)) : U := ⟨red (b i),hu _⟩
  have hi : LinearIndependent K f := LinearIndependent.of_comp U.subtype
    (independent red sat coord hc int b)
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

end
end CharTwo.Symbol.Integral
