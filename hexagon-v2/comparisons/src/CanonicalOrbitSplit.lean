import CanonicalOrbitNumerator

/-!
# A homogeneous top input of a perfect relative functional

A Frobenius splitting of positive exponent on the base restricts along
the inclusion into its first root extension. Perfection represents that
retraction by multiplication. No freeness is used.
-/

noncomputable section
namespace CanonicalOrbit
open CharTwo CharTwo.Canonical CharTwo.Vertex.FRegular
open PhaseTwo.ManuscriptVolume (Perfect Squares)
set_option autoImplicit false

section Square
variable {B R : Type} [CommRing B] [CommRing R] [Algebra B R]

theorem perfect_top [CharP R 2] (hi : Function.Injective (algebraMap B R))
    (hs : Squares B R) (h : StronglyFRegular B) {t : R →ₗ[B] B} (ht : Perfect t) :
    ∃ a, t a = 1 := by
  let := h.domain
  let := h.char
  obtain ⟨e,f,hp,hf,h1⟩ := h.strong.positive_one
  have ho (x : R) : ∃ y : B, algebraMap B R y = x^(2^e) := by
    obtain ⟨b,hb⟩ := hs x
    refine ⟨b^(2^(e-1)),?_⟩
    rw [map_pow,hb,← pow_mul,← pow_succ',Nat.sub_add_cancel hp]
  choose q hq using ho
  let u : R →ₗ[B] B :=
    { toFun := fun x => f (q x)
      map_add' := by
        intro x y
        have hh : q (x+y) = q x + q y := hi (by
          rw [hq,map_add,hq,hq,add_pow_char_pow])
        rw [hh,map_add]
      map_smul' := by
        intro b x
        have hh : q (b • x) = b^(2^e)*q x := hi (by
          rw [hq,Algebra.smul_def,mul_pow,map_mul,map_pow,hq])
        rw [hh,hf]
        rfl }
  obtain ⟨a,ha,-⟩ := ht u
  have hh : q 1 = 1 := hi (by rw [hq,one_pow,map_one])
  refine ⟨a,?_⟩
  simpa only [mul_one,show u 1 = f (q 1) from rfl,hh,h1] using ha 1

end Square

#print axioms CanonicalOrbit.perfect_top

end CanonicalOrbit
end
