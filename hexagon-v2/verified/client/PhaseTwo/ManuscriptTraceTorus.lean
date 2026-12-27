import PhaseTwo.ManuscriptTraceFields
import PhaseTwo.ManuscriptTraceCentral
import PhaseTwo.ManuscriptEarlyClass

/-!
# Restriction of the second derivative to the torus

Each summand of a character sum gives the tensor square of its
differential, even if the character is inseparable.
-/
namespace PhaseTwo.ManuscriptTrace
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction
open scoped Classical TensorProduct Pointwise
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option synthInstance.maxHeartbeats 160000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {G : AffineGroup K A} {H : AffineGroup K B}

open CharTwo.PhaseTwo.AC CharTwo.Symbol CharTwo.Lattice
open CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open _root_.PhaseTwo.ManuscriptCentral
variable {F : G.Flag} {d : F.Data} {f : A}

open _root_.PhaseTwo.ManuscriptOrbit.Trace (value)

variable [Infinite K]

def torus (F : G.Flag) (f : A) :
    (Fin F.rank → K) →ₗ[K] Module.Dual K (Fin F.rank → K) :=
  F.T.orbitAxes.dualMap.comp ((form G f).comp F.T.orbitAxes)

theorem torus_apply (x y : Fin F.rank → K) :
    torus F f x y = (F.T.orbitAxes y).val.lin (Cartier.field G (F.T.orbitAxes x) f) := rfl

theorem torus_add (g : A) (x y : Fin F.rank → K) :
    torus F (f+g) x y = torus F f x y + torus F g x y := by
  simp only [torus_apply,map_add]

theorem field_on_torus (sep : G.separating) {U : Finset F.P}
    (ht : ∀ t, (F.T.τ t).eval f = ∑ b ∈ U, (character b t : K))
    (x : Fin F.rank → K) (t : TorusPoints K F.rank) :
    (F.T.τ t).eval (Cartier.field G (F.T.orbitAxes x) f) =
      ∑ b ∈ U, (character b t : K) * value b x := by
  rw [←G.regular_apply,Cartier.value sep]
  have he := F.T.tangent_restrict (F.T.orbitAxes_mem x)
    (a := G.regularL (F.T.τ t)⁻¹ f) (b := ∑ b ∈ U, (character b t : K) • F.T.charLift b)
    (fun u => by
      rw [←G.regular_apply,G.regular_left,inv_inv,←map_mul,G.regular_apply,ht,map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [character_mul,Units.val_mul,map_smul,F.T.charLift_eval,smul_eq_mul])
  rw [he,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul,smul_eq_mul,← F.T.dChar_apply,F.T.orbitAxes_char]
  rfl

theorem torus_sum (sep : G.separating) {U : Finset F.P}
    (ht : ∀ t, (F.T.τ t).eval f = ∑ b ∈ U, (character b t : K))
    (x y : Fin F.rank → K) : torus F f x y = ∑ b ∈ U, value b x * value b y := by
  have he := F.T.tangent_restrict (F.T.orbitAxes_mem y)
    (a := Cartier.field G (F.T.orbitAxes x) f) (b := ∑ b ∈ U, value b x • F.T.charLift b)
    (fun t => by
      rw [field_on_torus sep ht,map_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul,F.T.charLift_eval,smul_eq_mul,mul_comm])
  rw [torus_apply,he,map_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul,smul_eq_mul,← F.T.dChar_apply,F.T.orbitAxes_char]
  rfl

omit [Infinite K] in
theorem class_add {g : A} (hf : ClassFunction G f) (hg : ClassFunction G g) :
    ClassFunction G (f + g) := by
  intro u v
  rw [map_add,map_add,hf,hg]

omit [Infinite K] in
theorem class_zero (G : AffineGroup K A) : ClassFunction G 0 :=
  fun _ _ => by rw [map_zero,map_zero]

end
end PhaseTwo.ManuscriptTrace
