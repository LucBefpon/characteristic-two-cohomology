import CharTwo.SymbolRankOneSymmetric

/-!
# Constructing the rank-one Gauss identities

Conjugating the symmetric three-factor identity by a torus element
of prescribed root value gives the full Gauss law. Consequently the
numerical root rank bound and absence of double roots suffice for all
parameter, generation, and weight-space data.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a : F.P} {g : G.Point K}

theorem Reflects.conjugate (h : d.Reflects a g) (t : TorusPoints K F.rank) :
    F.T.τ t * g * (F.T.τ t)⁻¹ =
      g * F.T.τ (cocharacter (d.coroot a) (character a t)⁻¹) := by
  have hi : cocharacter (d.coroot a) (character a t)⁻¹ =
      (cocharacter (d.coroot a) (character a t))⁻¹ := funext fun _ => inv_zpow _ _
  have he := congrArg (fun x => g*x*(F.T.τ t)⁻¹) (h t)
  rw [hi]
  simpa only [mul_comm t (cocharacter (d.coroot a) (character a t))⁻¹,map_mul,mul_assoc,
    mul_inv_cancel_left,mul_inv_cancel,mul_one] using he

variable [IsAlgClosed K]

theorem root_value (ha : a ∈ d.roots) (z : Kˣ) : ∃ t, character a t = z := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (z : K) (by decide : 0 < 2)
  have hn : x ≠ 0 := fun h => z.ne_zero (by rw [← hx,h,zero_pow (by decide : 2 ≠ 0)])
  refine ⟨cocharacter (d.coroot a) (Units.mk0 x hn),?_⟩
  rw [character_pair,(d.reflection _ ha).1,show (2:ℤ) = (↑(2 : ℕ)) from rfl,zpow_natCast]
  exact Units.ext (by rw [Units.val_pow_eq_pow_val];exact hx)

variable [CharP K 2]

theorem Reflects.gauss (P : F.Parameter a) (M : F.Parameter (-a)) (ha : a ∈ d.roots)
    (h : d.Reflects a g) (hg : g = P.u 1 * M.u 1 * P.u 1) (z : Kˣ) :
    M.u z = P.u (↑(z⁻¹) : K) * g * F.T.τ (cocharacter (d.coroot a) z) * P.u (↑(z⁻¹) : K) := by
  have he : M.u 1 = P.u 1 * g * P.u 1 := by
    rw [hg,← mul_assoc,← mul_assoc,← P.add,CharTwo.add_self_eq_zero,P.zero,
      one_mul,mul_assoc,← P.add,CharTwo.add_self_eq_zero,P.zero,mul_one]
  obtain ⟨t,ht⟩ := root_value ha z⁻¹
  have hh := congrArg (MulAut.conj (F.T.τ t)) he
  rw [map_mul,map_mul,MulAut.conj_apply,MulAut.conj_apply,MulAut.conj_apply,M.scales,P.scales,
    h.conjugate,character_neg,ht,inv_inv,mul_one,mul_one,← mul_assoc] at hh
  exact hh

variable [Algebra.FiniteType K A] [IsDomain A]

def RootLines.gaussRoot (p : d.RootLines) (h : d.RootRank) (hr : d.NoDouble)
    (a : F.P) (ha : a ∈ d.roots) : d.Root a := by
  let c := (p.symmetric h hr ha).choose
  let b := (p.symmetric h hr ha).choose_spec.choose
  let P := (p.upper _ ha).stretch c
  let M := (p.lower _ ha).stretch b
  let g := (p.upper _ ha).u c * (p.lower _ ha).u b * (p.upper _ ha).u c
  have hg : d.Reflects a g := (p.symmetric h hr ha).choose_spec.choose_spec
  refine ⟨P,M,fun t => p.positive _ ha (c*t),fun t => p.negative _ ha (b*t),g,
    hg.gauss P M ha ?_⟩
  change g = (p.upper _ ha).u (c*1) * (p.lower _ ha).u (b*1) * (p.upper _ ha).u (c*1)
  rw [mul_one,mul_one]

namespace RootRank
variable (h : d.RootRank) (hr : d.NoDouble)

def choices : ∀ a ∈ d.roots, d.Root a := (h.lines hr).gaussRoot h hr

def rootGroups : d.RootGroups := h.parameters (h.choices hr) hr

theorem spaces : (h.rootGroups hr).RootSpaces := h.rootSpaces (h.choices hr) hr

end RootRank
end
end CharTwo.AffineGroup.Flag.Data
