import PhaseTwo.ManuscriptSpringerConjugates

/-!
# The polynomial parameters cover exactly the needed Borel conjugates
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

namespace OppositeCharts
variable [IsAlgClosed K] (c : OppositeCharts d) (g : Geometry d) {i : d.roots}

open Coweights CharTwo.PhaseTwo.AC
variable (m : Coweights d) {x : G.Point K} (hx : x ∈ F.T.rising d.twiceRho)
include g hx

theorem specialize (t : Index d → K) (z : Node d → Kˣ) (hz : ∀ j, t (.inr j) = (z j : K))
    (a : TorusPoints K F.rank) (ha : ∀ i : d.roots, character i.val (m.torus z) = character i.val a) :
    atPoint c.right.patch (fun i => MvPolynomial.aeval t (c.orbitPolynomial x m i)) =
      (F.T.τ a * atPoint c.right.patch (t ∘ Sum.inl)) * x *
        (F.T.τ a * atPoint c.right.patch (t ∘ Sum.inl))⁻¹ := by
  let y := atPoint (c.rotateUpper x) (t ∘ Sum.inl)
  have hy : y ∈ F.T.rising d.twiceRho := by
    rw [show y = atPoint (c.rotateUpper x) (t ∘ Sum.inl) from rfl,c.rotate_at]
    exact stable_half (F := F) (F.T.rising_half _ (c.right.word.mem _)) hx
  have he : (fun i => MvPolynomial.aeval t (c.orbitPolynomial x m i)) =
      fun i => (character (c.upper.weight i) a : K) * y.eval (c.right.coord i) := by
    funext i
    rw [c.formula g m x i t z hz,ha,c.positive]
  rw [he,← c.right.word.action a (fun i => y.eval (c.right.coord i)),c.right.covers y hy,
    show y = atPoint (c.rotateUpper x) (t ∘ Sum.inl) from rfl,c.rotate_at]
  simp only [mul_inv_rev,mul_assoc]

theorem all_conjugates (b : G.Point K) (hb : b ∈ F.T.half d.twiceRho) :
    ∃ t : Index d → K, b*x*b⁻¹ =
      atPoint c.right.patch (fun i => MvPolynomial.aeval t (c.orbitPolynomial x m i)) := by
  obtain ⟨_,⟨a,rfl⟩,y,hy,rfl⟩ := F.T.half_mem.mp hb
  obtain ⟨z,hz⟩ := m.lift g a
  let t := Sum.elim (fun i => y.eval (c.right.coord i)) (fun j => (z j : K))
  refine ⟨t,?_⟩
  rw [c.specialize g m hx t z (fun _ => rfl) a hz,
    show t ∘ Sum.inl = (fun i => y.eval (c.right.coord i)) from rfl,c.right.covers y hy]

theorem in_orbit (t : Index d → K)
    (ht : ∀ i ∈ simples d, MvPolynomial.aeval t (c.orbitPolynomial x m i) ≠ 0) :
    ∃ y : G.Point K, atPoint c.right.patch
      (fun i => MvPolynomial.aeval t (c.orbitPolynomial x m i)) = y*x*y⁻¹ := by
  have he (j : Node d) : t (Sum.inr j) ≠ 0 := by
    let i : d.roots := ⟨j.val,node_root j⟩
    have h := ht i (mem_simples.mpr j.property)
    intro hz
    apply h
    rw [c.orbit_coordinate g m hx j.property,map_mul,map_pow,MvPolynomial.aeval_X,
      show t (.inr (⟨i.val,j.property⟩ : Node d)) = 0 from hz,zero_pow m.positive.ne',mul_zero]
  let z := fun j => Units.mk0 _ (he j)
  exact ⟨_,c.specialize g m hx t z (fun _ => rfl) (m.torus z) (fun _ => rfl)⟩

end OppositeCharts

end
end PhaseTwo.ManuscriptSpringer
