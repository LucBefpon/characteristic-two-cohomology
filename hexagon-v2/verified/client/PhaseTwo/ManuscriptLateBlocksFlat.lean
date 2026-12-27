import PhaseTwo.CoverProjection
import PhaseTwo.DerivedCoverSchemeKernel
import PhaseTwo.RepDModuleDescent

/-! # Theorem 12.6, multiplication of semisimple factors

For the multiplication map onto a simply connected group, surjectivity
on closed points and centrality on all test algebras suffice. Finiteness
is descended from the self fiber product, a quotient on rings of the
product of the source with its finite scheme center.
-/
namespace PhaseTwo.ManuscriptLate.Blocks
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.DerivedCover PhaseTwo.Rep
open scoped TensorProduct
open Algebra.TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 890000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {L : AffineGroup K B} {π : L.Hom G}

def Central (π : L.Hom G) : Prop :=
  ∀ {R : Type} [CommRing R] [Algebra K R] (z : L.Point R), π.point z = 1 →
    z ∈ Subgroup.center (L.Point R)

theorem finite (hs : Semisimple L) (hf : OrbitOpen.FaithfullyFlat π.pull.toRingHom)
    (hc : Central π) : π.pull.toRingHom.Finite := by
  let : Algebra A B := π.pull.toRingHom.toAlgebra
  let : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq fun k => (π.pull.commutes k).symm
  apply finite_descend (M := B) hf.pure
  let R := B ⊗[A] B
  let l : B →ₐ[K] R := (includeLeft (R := A) (S := A) (A := B) (B := B)).restrictScalars K
  let r : B →ₐ[K] R := (includeRight (R := A) (A := B) (B := B)).restrictScalars K
  let x : L.Point R := ⟨l⟩
  let y : L.Point R := ⟨r⟩
  have he : π.point x = π.point y := by
    apply Point.ext
    apply AlgHom.ext
    intro a
    have ha : π.pull a = a • (1 : B) := by rw [Algebra.smul_def,mul_one]; rfl
    change (π.pull a) ⊗ₜ[A] (1 : B) = (1 : B) ⊗ₜ[A] (π.pull a)
    rw [ha,TensorProduct.smul_tmul]
  let Z := SchemeCenter.equations L
  have hz : x⁻¹ * y ∈ (Z.incl.point (R := R)).range := by
    rw [Z.range]
    intro U _ _ φ
    apply hc
    exact (SchemeKernel.equations π).extend φ (x⁻¹*y)
      (show π.point (x⁻¹*y) = 1 by rw [map_mul,map_inv,he,inv_mul_cancel])
  obtain ⟨z,hz⟩ := hz
  let p : B ⊗[K] Z.Coord →ₐ[B] R :=
    lift (Algebra.ofId B R) z.eval (fun _ _ => Commute.all _ _)
  have hleft (b : B) : l b ∈ p.range := p.range.algebraMap_mem b
  have hright (b : B) : r b ∈ p.range := by
    have eq : x * Z.incl.point z = y := by rw [hz,mul_inv_cancel_left]
    change y.eval b ∈ p.range
    rw [← eq,Point.mul_eval]
    induction L.Δ b using TensorProduct.inductionOn with
    | add _ _ ha hb => rw [map_add]; exact p.range.add_mem ha hb
    | tmul a c =>
      rw [productMap_apply_tmul]
      exact ⟨a ⊗ₜ[K] Z.incl.pull c,lift_tmul _ _ _ _ _⟩
  let : Module.Finite K Z.Coord := hs.finite
  apply Module.Finite.of_surjective p.toLinearMap
  intro t
  change t ∈ p.range
  induction t using TensorProduct.inductionOn with
  | add _ _ ha hb => exact p.range.add_mem ha hb
  | tmul a b =>
    have e : l a * r b = a ⊗ₜ[A] b := by
      change (a ⊗ₜ[A] (1 : B)) * ((1 : B) ⊗ₜ[A] b) = _
      rw [tmul_mul_tmul,mul_one,one_mul]
    rw [← e]
    exact p.range.mul_mem (hleft _) (hright _)

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] [Algebra.FiniteType K B]

theorem split (red : G.Reductive) (h : SimplyConnected G) (hs : Semisimple L)
    (ho : Function.Surjective (π.point (R := K))) (hc : Central π) :
    ∃ e : L.Isomorphism G, e.hom = π := by
  let := hs.reductive.domain
  have hf := Cover.faithful red ho
  exact h π hs.reductive ⟨finite hs hf hc,hf,fun _ _ _ => hc⟩

end
end PhaseTwo.ManuscriptLate.Blocks
