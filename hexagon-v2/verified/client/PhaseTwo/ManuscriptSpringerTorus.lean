import PhaseTwo.ManuscriptSpringerCoweights

/-!
# Polynomial extension of the torus action to the coordinate planes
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

open CharTwo.PhaseTwo.AC
variable [IsAlgClosed K]

namespace Coweights
variable (c : Coweights d)

abbrev Index (d : F.Data) := ↥d.roots ⊕ Node d

def scale (c : Coweights d) (i : d.roots) : MvPolynomial (Index d) K :=
  ∏ j : Node d, MvPolynomial.X (Sum.inr j)^(Lattice.pair i.val (c.rays j)).toNat

def torus (c : Coweights d) (t : Node d → Kˣ) : TorusPoints K F.rank :=
  ∏ j, cocharacter (c.rays j) (t j)

omit [IsAlgClosed K] in
theorem simple (i : d.roots) (hi : i.val ∈ simpleRoots d.roots) :
    c.scale i = MvPolynomial.X (Sum.inr (⟨i.val,hi⟩ : Node d))^c.n := by
  let j : Node d := ⟨i.val,hi⟩
  rw [scale,Finset.prod_eq_single_of_mem j (Finset.mem_univ _)]
  · rw [c.dual j j,ite_eq_left rfl,Int.toNat_natCast]
  intro l _ hl
  rw [c.dual j l,ite_eq_right (Ne.symm hl),Int.toNat_zero,pow_zero]

theorem scale_apply (g : Geometry d) (i : d.roots) (t : Index d → K)
    (z : Node d → Kˣ) (hz : ∀ j, t (.inr j) = (z j : K)) :
    MvPolynomial.aeval t (c.scale i) = (character i.val (c.torus z) : K) := by
  let φ : TorusPoints K F.rank →* K := {
    toFun u := (character i.val u : K)
    map_one' := by rw [character_one,Units.val_one]
    map_mul' := fun u v => by rw [character_mul,Units.val_mul] }
  change _ = φ _
  rw [torus,scale,map_prod,map_prod]
  refine Finset.prod_congr rfl (fun j _ => ?_)
  change _ = (character i.val (cocharacter (c.rays j) (z j)) : K)
  rw [map_pow,MvPolynomial.aeval_X,hz,character_pair,←Units.val_pow_eq_pow_val,←zpow_natCast,
    Int.toNat_of_nonneg (c.nonnegative g _ _)]

theorem lift (g : Geometry d) (t : TorusPoints K F.rank) :
    ∃ z : Node d → Kˣ, ∀ i : d.roots, character i.val (c.torus z) = character i.val t := by
  choose z hz using fun j : Node d => Lattice.unit_power c.n (by exact_mod_cast c.positive)
    (character j.val t)
  let S : AddSubmonoid F.P := {
    carrier := {b | character b (c.torus z) = character b t}
    zero_mem' := by simp
    add_mem' := fun {a b} ha hb => by
      change character a (c.torus z) = character a t at ha
      change character b (c.torus z) = character b t at hb
      change character (a+b) _ = _
      rw [character_add,character_add,ha,hb] }
  refine ⟨z,fun i => of_nodes g.support.positive S ?_ i⟩
  intro j
  let i : d.roots := ⟨j.val,node_root j⟩
  let w := Sum.elim (fun _ : d.roots => (0 : K)) (fun l : Node d => (z l : K))
  have h := c.scale_apply g i w z (fun _ => rfl)
  rw [c.simple i j.property,map_pow,MvPolynomial.aeval_X] at h
  apply Units.ext
  change (character i.val (c.torus z) : K) = (character j.val t : K)
  rw [←h,←hz j,zpow_natCast,Units.val_pow_eq_pow_val]
  rfl

end Coweights

end
end PhaseTwo.ManuscriptSpringer
