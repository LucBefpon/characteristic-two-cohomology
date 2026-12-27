import PhaseTwo.ManuscriptChowCut
import PhaseTwo.ManuscriptChowLocal

/-!
# The local cycle has codimension at least three
-/
namespace PhaseTwo.ManuscriptChow
noncomputable section
open CharTwo CharTwo.ExtensionA204.ChowObstruction
open _root_.PhaseTwo.Parity Module
open scoped Classical TensorProduct Polynomial
set_option autoImplicit false
set_option maxHeartbeats 760000
set_option synthInstance.maxHeartbeats 120000

variable {F R A B : Type} [Field F] [CommRing R] [CommRing A] [CommRing B]

open Algebra.TensorProduct
variable {D : Type} [CommRing D]
    [Algebra F R] [Algebra F D] [Algebra F A] [Algebra F B]

open Algebra
namespace Motion
variable (m : Motion F R D) {z : R →ₐ[F] F} {o : D →ₐ[F] F}
    {r : R →ₐ[F] A} {w : A →ₐ[F] F}

theorem point_eval (r : R →ₐ[F] A) (o : D →ₐ[F] F) (w : A →ₐ[F] F)
    (he : w.comp r = o.comp (m.translated z)) :
    ∃ v : A ⊗[F] D →ₐ[F] F, v.comp (m.projection r) = z := by
  let v := Algebra.TensorProduct.lift w o (fun _ _ => Commute.all _ _)
  have hl : v.comp includeLeft = w := by
    apply AlgHom.ext
    intro x
    change v (x ⊗ₜ[F] (1 : D)) = w x
    simp only [v,lift_tmul,map_one,mul_one]
  have hr : v.comp includeRight = o := by
    apply AlgHom.ext
    intro x
    change v ((1 : A) ⊗ₜ[F] x) = o x
    simp only [v,lift_tmul,map_one,one_mul]
  have hp := (m.over_iff r z v).mpr (by rw [hl,hr,he])
  exact ⟨v,AlgHom.ext fun x => hp x⟩

theorem point_unique (hr : Function.Surjective r)
    (ho : RingHom.ker o ≤ m.pulled (RingHom.ker r) z)
    {v : A ⊗[F] D →ₐ[F] F} (hv : v.comp (m.projection r) = z)
    (q : A ⊗[F] D →ₐ[F] B) (hq : Over (m.projection r) z q) :
    RingHom.ker v ≤ RingHom.ker q := by
  let l := (Algebra.ofId F B).comp v
  have hl : Over (m.projection r) z l := fun x =>
    congrArg (algebraMap F B) (DFunLike.congr_fun hv x)
  have h (f : A ⊗[F] D →ₐ[F] B) (hf : Over (m.projection r) z f) :
      f.comp includeRight = (Algebra.ofId F B).comp o := by
    have he := (m.over_iff _ _ _).mp hf
    let k := f.comp (includeRight : D →ₐ[F] A ⊗[F] D)
    have hk : RingHom.ker o ≤ RingHom.ker k := by
      apply ho.trans
      apply Ideal.map_le_iff_le_comap.mpr
      intro x hx
      change ((f.comp includeRight).comp (m.translated z)) x = 0
      rw [← he,AlgHom.comp_apply,show r x = 0 from hx,map_zero]
    apply AlgHom.ext
    intro x
    have hz : x - algebraMap F D (o x) ∈ RingHom.ker o := by
      rw [RingHom.mem_ker,map_sub,o.commutes,Algebra.algebraMap_self_apply,sub_self]
    have hc : k (x-algebraMap F D (o x)) = 0 := hk hz
    rw [map_sub,k.commutes,sub_eq_zero] at hc
    exact hc
  have hd := (h q hq).trans (h l hl).symm
  have heq : q = l := by
    apply Algebra.TensorProduct.ext
    · apply AlgHom.ext
      intro x
      obtain ⟨y,rfl⟩ := hr x
      have h₁ := (m.over_iff _ _ _).mp hq
      rw [hd,← (m.over_iff _ _ _).mp hl] at h₁
      exact DFunLike.congr_fun h₁ y
    exact hd
  rw [heq]
  intro x hx
  change algebraMap F B (v x) = 0
  rw [show v x = 0 from hx,map_zero]

theorem expected_dimension [IsDomain R] [IsDomain A] [FiniteType F A] [FiniteType F D]
    [IsDomain (A ⊗[F] D)] (hn : Normalization F R) (hr : Function.Surjective r)
    (he : w.comp r = o.comp (m.translated z))
    (ho : RingHom.ker o ≤ m.pulled (RingHom.ker r) z) :
    trdeg F (A ⊗[F] D) ≤ trdeg F R := by
  let := tensor_finiteType (F := F) (A := A) (B := D)
  obtain ⟨v,hv⟩ := m.point_eval r o w he
  refine dimension_bound hn (m.projection r) v ?_
  rw [hv]
  intro P _ hp
  have h := m.point_unique hr ho hv (Ideal.Quotient.mkₐ F P) hp
  exact fun x hx => Ideal.Quotient.eq_zero_iff_mem.mp (h hx)

theorem cycle_bound [IsDomain R] [FiniteType F R] [FiniteType F D]
    (hn : Normalization F R)
    (hd : ∀ (A : Type) [CommRing A] [Algebra F A] [IsDomain A],
      IsDomain (A ⊗[F] D) ∧ trdeg F (A ⊗[F] D) = trdeg F A + 3)
    (I : Ideal R) (ho : m.pulled I z = RingHom.ker o) :
    (codimThree F R).bound (localPart (o.comp (m.translated z)) I) := by
  have hi : I ≤ RingHom.ker (o.comp (m.translated z)) :=
    fun _ hx => ho.le (Ideal.mem_map_of_mem (m.translated z) hx)
  obtain ⟨Y,_,_,_,p,v,hp,hv,hI,hy⟩ := local_component _ _ hi
  let := Algebra.FiniteType.of_surjective p hp
  have hk : RingHom.ker o ≤ m.pulled (RingHom.ker p) z :=
    ho.ge.trans (Ideal.map_mono hI)
  obtain ⟨hY,he⟩ := hd Y
  right
  exact (add_le_add_left hy _).trans (he.ge.trans (m.expected_dimension hn hp hv hk))

end Motion

end
end PhaseTwo.ManuscriptChow
