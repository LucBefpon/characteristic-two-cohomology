import CharTwo.VertexCartanGorenstein

/-!
# A positive grading on the Cartan algebra for the Rees family

The Laurent exponent j contributes degree j and the height contributes
twice its usual degree. Thus a leading section in weight λ that has
been moved by t^(-d(λ)) has degree 2h(λ)-d(λ).
-/
namespace CharTwo.AffineGroup.Flag.Data
noncomputable section
open Vertex
set_option autoImplicit false
set_option maxHeartbeats 750000
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} (d : F.Data)


def sloped (a : F.P) : ℤ := 2 * d.height a - d.degree a

theorem sloped_add (a b : F.P) : d.sloped (a+b) = d.sloped a + d.sloped b := by
  simp only [sloped,height_add,degree_add]
  omega

theorem height_le_sloped (i : d.Λ) : d.height i.val ≤ d.sloped i.val := by
  have := d.degree_le_height i
  unfold sloped
  omega

theorem sloped_nonneg (i : d.Λ) : 0 ≤ d.sloped i.val :=
  (d.height_nonneg i).trans (d.height_le_sloped i)

variable [Infinite K]

abbrev slopedPart (q : ℤ) (x : d.Cartan) := x ∈ d.cartanPiece d.sloped q

def slopedGrading : Regular.Grading (algebraMap K d.Cartan) d.slopedPart :=
  Indexed.grading d.cartanFamily (fun i => d.sloped i.val)
    (fun i j => d.sloped_add i.val j.val) d.sloped_nonneg

variable {d}

theorem degree_positive_sloped (q : ℤ) (x : d.Cartan) (hq : 0 < q)
    (hx : d.degreePart q x) : d.slopedGrading.proj 0 x = 0 := by
  apply Indexed.ext
  intro i
  change (Indexed.project d.cartanFamily (fun j => d.sloped j.val) 0 x).val.coeff i = 0
  rw [Indexed.coeff_project]
  split
  · next hi =>
      have := (d.degree_le_height i).trans (d.height_le_sloped i)
      exact hx i (by omega)
  rfl

variable [IsAlgClosed K] [IsDomain d.Cartan]

theorem Expansion.sloped_connected (h : d.Expansion)
    (hf : Module.Finite K (d.nabla 0)) : Free.Connected K d.slopedPart := by
  apply cartan_connected_of_zero d.sloped d.slopedGrading _ hf
  intro i hi
  exact h.height_eq_zero.mp (le_antisymm ((d.height_le_sloped i).trans hi.le) (d.height_nonneg i))

variable [CharP K 2] [Algebra.FiniteType K d.Cartan]

theorem Expansion.sloped_pairing (h : d.Expansion)
    (hf : Module.Finite K (d.nabla 0)) (hp : Free.RegularPairing K d.degreePart) :
    Free.ResiduePairing K d.slopedPart :=
  hp.change_grading d.cartanDegreeGrading d.slopedGrading (h.degree_connected hf)
    (h.sloped_connected hf) degree_positive_sloped

end
end CharTwo.AffineGroup.Flag.Data
