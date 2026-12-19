import CharTwo.CartanDirections
import CharTwo.CartanTop
import CharTwo.LocalBorelFamily

/-!
# A finite polynomial map on the ordered positive cell

Evaluate the translates of one normalized regular section at the
rank-one representatives. Their torus weights are the positive roots
times the respective pairings. The Gauss formula at one fixes their
values on the individual coordinate axes.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice MvPolynomial
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace RootGroups
variable (p : d.RootGroups)

abbrev upperWord (z : ↥d.roots → K) := p.factors Finset.univ.toList z

theorem factors_axis (i : d.roots) (l : List ↥d.roots) (hl : l.Nodup) (hi : i ∈ l) :
    p.factors l (Polar.axis K i) = (p.root i.val i.property).plus.u 1 := by
  induction l with
  | nil => contradiction
  | cons j l ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp hl
    rw [factors,List.map_cons,List.prod_cons,Polar.axis]
    by_cases h : j = i
    · subst j
      rw [ite_eq_left rfl,mul_eq_left]
      apply List.prod_eq_one
      rintro _ hb
      obtain ⟨b,hbl,rfl⟩ := List.mem_map.mp hb
      have hbi : b ≠ i := fun e => hn (e ▸ hbl)
      rw [Polar.axis,ite_eq_right hbi,Parameter.zero]
    rw [ite_eq_right h,Parameter.zero,one_mul]
    exact ih hnd ((List.mem_cons.mp hi).resolve_left (Ne.symm h))

theorem word_axis (i : d.roots) :
    p.upperWord (Polar.axis K i) = (p.root i.val i.property).plus.u 1 :=
  p.factors_axis i _ (Finset.nodup_toList _) (Finset.mem_toList.mpr (Finset.mem_univ i))

theorem word_torus (t : TorusPoints K F.rank) (z : ↥d.roots → K) :
    p.upperWord (Polar.act (fun i => i.val) t z) = F.T.τ t * p.upperWord z * (F.T.τ t)⁻¹ := by
  change _ = MulAut.conj (F.T.τ t) _
  rw [upperWord,upperWord,factors,factors,map_list_prod,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply,MulAut.conj_apply,Parameter.scales]
  rfl

variable [Infinite K]

def upperChart : A →ₐ[K] MvPolynomial ↥d.roots K := (p.universal Finset.univ.toList X).eval

theorem upperChart_at (x : A) (z : ↥d.roots → K) :
    aeval z (p.upperChart x) = G.regular x (p.upperWord z) := by
  rw [upperChart,← Point.extend_eval,universal_at]
  simp only [aeval_X]
  rfl

end RootGroups

end
end CharTwo.AffineGroup.Flag.Data
