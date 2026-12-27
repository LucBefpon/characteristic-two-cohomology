import PhaseTwo.ManuscriptSpringerFactor
import PhaseTwo.SplitOpenImage
import PhaseTwo.ManuscriptSteinbergBigCell

/-!
# A principal neighborhood in a product of closed subgroups
-/
namespace PhaseTwo.ManuscriptSpringer
noncomputable section
open CharTwo CharTwo.AffineGroup PhaseTwo.ManuscriptPicard.Unipotent
open PhaseTwo.ManuscriptPicard.Unipotent.Depth
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 820000
set_option synthInstance.maxHeartbeats 150000

variable {K A B C E L : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C] [Field E] [Algebra K E] [Field L] [Algebra K L]
    {G : AffineGroup K A} {r p n : ℕ} {χ : Fin r → A} {ι σ : Type}

open CharTwo.Lattice CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.AffineGroup.Flag.Path CharTwo.AffineGroup.Point PhaseTwo.Manuscript.Forms
open Polynomial
open scoped Polynomial
variable {F : G.Flag} {d : F.Data} {η θ : F.Y} {a : F.P}

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem product_open (J H : Subgroup (G.Point K))
    (hj : G.Closed (↑J : Set (G.Point K))) (hh : G.Closed (↑H : Set (G.Point K)))
    (hd : ∀ a : A, (∀ x ∈ J, ∀ y ∈ H, (x*y).eval a = 0) → a = 0) :
    ∃ a : A, (1 : G.Point K).eval a ≠ 0 ∧ ∀ g : G.Point K, g.eval a ≠ 0 →
      ∃ x ∈ J, ∃ y ∈ H, g = x*y := by
  obtain ⟨R,_,_,_,p,hp⟩ := hj.parametrized.mul hh.parametrized
  have hi : Function.Injective p.eval := by
    apply (injective_iff_map_eq_zero _).mpr
    intro b hb
    apply hd
    intro x hx y hy
    obtain ⟨f,hf⟩ := (hp _).mp (Set.mul_mem_mul hx hy)
    rw [←hf,Point.extend_eval,hb,map_zero]
  obtain ⟨b,hb,hs⟩ := SplitOpen.image p.eval hi
  have cover (z : G.Point K) (hz : z.eval b ≠ 0) : z ∈ (↑J : Set (G.Point K)) * ↑H := by
    obtain ⟨f,hf⟩ := hs z.eval hz
    exact (hp _).mpr ⟨f,Point.ext hf⟩
  obtain ⟨z,hz⟩ : ∃ z : G.Point K, z.eval b ≠ 0 := by
    by_contra! h
    exact hb (G.separating_of_reduced fun g => (h g).trans (map_zero _).symm)
  obtain ⟨x,hx,y,hy,rfl⟩ := cover _ hz
  let a := (base A x * G.generic * base A y).eval b
  have he (u : G.Point K) : u.eval a = (x*u*y).eval b := by
    unfold a
    rw [←Point.extend_eval,map_mul,map_mul,extend_base,extend_generic,extend_base]
    rfl
  refine ⟨a,by rw [he,mul_one];exact hz,fun g hg => ?_⟩
  rw [he] at hg
  obtain ⟨l,hl,r,hr,hg'⟩ := cover _ hg
  refine ⟨x⁻¹*l,J.mul_mem (J.inv_mem hx) hl,r*y⁻¹,H.mul_mem hr (H.inv_mem hy),?_⟩
  change l*r = x*g*y at hg'
  rw [mul_assoc,←mul_assoc l,hg']
  simp only [mul_assoc,mul_inv_cancel,mul_one,inv_mul_cancel_left]

end
end PhaseTwo.ManuscriptSpringer
