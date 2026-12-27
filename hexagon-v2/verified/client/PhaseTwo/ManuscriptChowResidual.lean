import PhaseTwo.ManuscriptChowIntersect

/-!
# Transport of multiplicity relations to a general fiber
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

open CharTwo.OrbitOpen

theorem extended_smul [Algebra R A] (I : Ideal R) (y : A) :
    y ∈ I.map (algebraMap R A) ↔ y ∈ I • (⊤ : Submodule R A) := by
  rw [Ideal.smul_top_eq_map]
  rfl

theorem free_criterion [Algebra R A] [Module.Free R A] (I : Ideal R) (y : A) :
    y ∈ I.map (algebraMap R A) ↔ ∀ f : A →ₗ[R] R, f y ∈ I := by
  rw [extended_smul]
  constructor
  · intro h f
    have he : I • (⊤ : Submodule R A) ≤ Submodule.comap f I := by
      apply Submodule.smul_le.mpr
      intro r hr x _
      change f (r • x) ∈ I
      rw [map_smul,smul_eq_mul]
      exact I.mul_mem_right _ hr
    exact he h
  intro h
  let b := Module.Free.chooseBasis R A
  rw [← b.linearCombination_repr y,Finsupp.linearCombination_apply,Finsupp.sum]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem_smul (h (b.coord j)) Submodule.mem_top)

theorem residual_free [Algebra R A] [Module.Free R A] (I : Ideal R) (x : R) :
    residual (I.map (algebraMap R A)) (algebraMap R A x) =
      (residual I x).map (algebraMap R A) := by
  ext y
  change algebraMap R A x * y ∈ I.map (algebraMap R A) ↔ _
  rw [free_criterion,free_criterion,← Algebra.smul_def]
  simp only [map_smul,smul_eq_mul]
  rfl

variable [Algebra F R] [Algebra F A] [Algebra F B]

theorem mem_image {q : A →ₐ[F] B} (hq : Function.Surjective q) (I : Ideal A) (x : A) :
    q x ∈ I.map q ↔ x ∈ I ⊔ RingHom.ker q := by
  rw [Ideal.mem_map_iff_of_surjective _ hq]
  constructor
  · rintro ⟨y,hy,he⟩
    have h : x-y ∈ RingHom.ker q := by rw [RingHom.mem_ker,map_sub,he,sub_self]
    exact Submodule.mem_sup.mpr ⟨_,hy,_,h,add_sub_cancel _ _⟩
  intro h
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  exact ⟨y,hy,by rw [map_add,show q z = 0 from hz,add_zero]⟩

theorem residual_image {i : R →ₐ[F] A} {z : R →ₐ[F] F} {s : R}
    {p : A →ₐ[F] B} (hp : Function.Surjective p) (he : RingHom.ker p = fiberIdeal i z)
    (I : Ideal A) (x : A)
    (h : BasicOn ((Ideal.Quotient.mkₐ F (cut I x)).comp i) s) (hs : z s ≠ 0) :
    residual (I.map p) (p x) = (residual I x).map p := by
  ext y
  obtain ⟨b,rfl⟩ := hp y
  change p x * p b ∈ I.map p ↔ _
  rw [← map_mul,mem_image hp,mem_image hp,he]
  change b ∈ residual (I ⊔ fiberIdeal i z) x ↔ _
  rw [residual_exact (q := Ideal.Quotient.mkₐ F (cut I x))
    (Ideal.Quotient.mkₐ_surjective _ _) (Ideal.Quotient.mkₐ_ker F _) h hs]

end
end PhaseTwo.ManuscriptChow
