import CharTwo.SymbolRankOneCell

/-!
# Moving the torus factor off a rank-one representative

Write a prescribed reflection as the quotient of two points of the
rank-one cell. Sliding the two torus factors together and removing
their ratio preserves the reflection law. The remaining representative
is a product of three parameter values.
-/
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a : F.P} {g : G.Point K}

def Reflects (d : F.Data) (a : F.P) (g : G.Point K) : Prop :=
  ∀ t, g⁻¹ * F.T.τ t * g = F.T.τ (t * (cocharacter (d.coroot a) (character a t))⁻¹)

theorem Reflects.torus (h : d.Reflects a g) (s : TorusPoints K F.rank) :
    d.Reflects a ((F.T.τ s)⁻¹ * g) := by
  intro t
  calc
    _ = g⁻¹ * (F.T.τ s * F.T.τ t * (F.T.τ s)⁻¹) * g := by
      rw [mul_inv_rev,inv_inv]
      simp only [mul_assoc]
    _ = _ := by rw [← map_mul,mul_comm s,map_mul,mul_inv_cancel_right,h]

theorem Reflects.flip (h : d.Reflects a g) (ha : a ∈ d.roots) (z : Kˣ) :
    F.T.τ (cocharacter (d.coroot a) z) * g =
      g * (F.T.τ (cocharacter (d.coroot a) z))⁻¹ := by
  let t := cocharacter (d.coroot a) z
  have hz : cocharacter (d.coroot a) (z^(2:ℤ)) = t*t := by
    funext i
    change (z^(2:ℤ))^(d.coroot a i) = z^(d.coroot a i) * z^(d.coroot a i)
    rw [show (2:ℤ) = 1+1 from rfl,zpow_add,zpow_one,mul_zpow]
  have he := h t
  rw [show character a t = z^(2:ℤ) from (character_pair _ _ _).trans (by
    rw [(d.reflection _ ha).1]),hz,mul_inv_rev,← mul_assoc t, mul_inv_cancel,one_mul,
    map_inv] at he
  rw [← he]
  simp only [mul_assoc,mul_inv_cancel_left,t]

variable [CharP K 2]

theorem middle_product (P : F.Parameter a) (M : F.Parameter (-a))
    (x y v w : K) (s t : TorusPoints K F.rank) :
    ∃ c b : K, (F.T.τ (s*t⁻¹))⁻¹ * (P.u x * F.T.τ s * M.u v *
      (P.u y * F.T.τ t * M.u w)⁻¹) = P.u c * M.u b * P.u y := by
  let r := s*t⁻¹
  refine ⟨(character a r⁻¹ : K)*x,(character (-a) t : K)*(v+w),?_⟩
  rw [← P.scales,← M.scales,M.add,map_inv F.T.τ r,inv_inv,mul_inv_rev,mul_inv_rev,
    P.involution,M.involution]
  have hr : F.T.τ r * F.T.τ t = F.T.τ s := by
    rw [← map_mul,show r*t = s from inv_mul_cancel_right s t]
  simp only [mul_assoc]
  rw [← mul_assoc (F.T.τ r) (F.T.τ t),hr]

namespace RootLines
variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] (p : d.RootLines)

theorem representative (h : d.RootRank) (hr : d.NoDouble) (ha : a ∈ d.roots) :
    ∃ c b e : K, d.Reflects a ((p.upper _ ha).u c * (p.lower _ ha).u b * (p.upper _ ha).u e) := by
  obtain ⟨η,he⟩ := h.support.positive.isolate hr ha
  obtain ⟨g,hg⟩ := (d.reflection _ ha).2
  have hf : F.LineFixed η g := LineFixed.reflection (d := d) he.root hg
  obtain ⟨_,⟨_,⟨_,⟨x,rfl⟩,_,⟨s,rfl⟩,rfl⟩,_,⟨v,rfl⟩,rfl⟩,
          _,⟨_,⟨_,⟨y,rfl⟩,_,⟨t,rfl⟩,rfl⟩,_,⟨w,rfl⟩,rfl⟩,hz⟩ := p.decompose h ha he hf
  obtain ⟨c,b,hu⟩ := middle_product (p.upper _ ha) (p.lower _ ha) x y v w s t
  refine ⟨c,b,y,?_⟩
  rw [← hu,← hz]
  exact Reflects.torus hg _

end RootLines
end
end CharTwo.AffineGroup.Flag.Data
