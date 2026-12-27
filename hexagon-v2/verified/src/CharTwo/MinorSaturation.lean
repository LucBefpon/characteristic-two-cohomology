import CharTwo.MinorDescent
import CharTwo.VertexRhoSquare

/-!
# Saturation of the monoid of principal sections

For an even weight the right invariant derivatives vanish at the
identity, then on the dense cell by the translation formula. Smoothness
identifies the common kernel of these derivatives with the squares.
Together with the descent lemma this removes arbitrary multiples.
-/
namespace CharTwo.AffineGroup.Flag.Data.RootGroups.RootSpaces
open CharTwo.Lattice CharTwo.AffineGroup.Cartier
noncomputable section
set_option autoImplicit false
variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K] [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
  {p : d.RootGroups} (h : p.RootSpaces) (hc : F.T.SelfCentralizing)
  {a : F.P} {x : A}
include h hc

theorem minor_origin (sep : G.separating) (hx : F.Minor (a+a) x) (w : G.lie) :
    G.ε (field G w x) = 0 := by
  let L := G.ε.toLinearMap.comp ((field G).flip x)
  apply h.lie_cases hc L ⊥ _ _ _ w
  · intro t ht
    change G.ε (field G t x) = 0
    rw [hx.torus.tangent sep ht,neg_add,F.T.dChar_add ht,CharTwo.add_self_eq_zero,zero_smul,map_zero]
  · intro b hb
    let r := p.root b hb
    have he : r.plus.path.eval x = Polynomial.C 1 := by
      apply Polynomial.funext
      intro z
      have hh := hx.at_product (r.positive z) 1 (unipotents_one F.minus)
      rw [map_one,mul_one,mul_one,character_one,Units.val_one] at hh
      rw [← Point.specializeAt_eval,r.plus.path_at,hh,Polynomial.eval_C]
    change G.ε (field G r.plus.vector x) = 0
    rw [← G.regular_one,parameter_value sep,inv_one,map_one G.regularL,one_apply_eq_self,he,Polynomial.coeff_C]
    simp
  · intro b hb
    change G.ε (field G (p.root b hb).minus.vector x) = 0
    rw [hx.lower.kills sep (p.root b hb), map_zero]

theorem minor_derivative [IsDomain A] (sep : G.separating) (hx : F.Minor (a+a) x)
    (w : G.lie) : field G w x = 0 := by
  apply h.dense_product hc
  rintro u hu t ⟨s,rfl⟩ v hv
  let g := F.T.τ s*v
  have he : G.regularR g x = (character (-(a+a)) s : K) • x := by
    rw [show g = _ from rfl,map_mul,mul_apply_eq_comp,hx.lower _ hv,hx.torus s]
  change G.regular (field G w x) (u*F.T.τ s*v) = 0
  rw [mul_assoc,← G.regular_right,Cartier.conjugate,he,map_smul,map_smul,Pi.smul_apply]
  have hu' : G.regular (field G (localAd g w) x) u = 0 := by
    have e := commute sep u⁻¹ (localAd g w) x
    rw [hx.upper _ (unipotents_inv hu)] at e
    have he' := congrArg (fun z => G.regular z 1) e
    change G.regular (field G (localAd g w) x) 1 =
      G.regular (G.regularL u⁻¹ (field G (localAd g w) x)) 1 at he'
    rwa [G.regular_one,h.minor_origin hc sep hx,G.regular_left,inv_inv,mul_one,eq_comm] at he'
  rw [hu',smul_zero]

theorem halve [IsDomain A] (s : G.Smooth) (h₂ : F.Realized (a+a)) : F.Realized a := by
  obtain ⟨x,hx⟩ := h₂
  have sep := G.separating_of_smooth s
  have sq := smooth_square sep s (h.minor_derivative hc sep hx)
  obtain ⟨y,hy⟩ := squares_root (fun k => IsAlgClosed.exists_pow_nat_eq k (by decide : 0 < 2)) sq
  refine ⟨y,Minor.root (by decide : 0 < 2) ?_ ?_⟩
  · rw [hy,two_smul]
    exact hx
  · apply frobenius_inj K 2
    rw [frobenius_def,← map_pow,hy,hx.norm,map_one]

theorem saturate [IsDomain A] [IsIntegrallyClosed A] (s : G.Smooth)
    {m : ℕ} (hm : 0 < m) (h₀ : F.Realized (m • a)) : F.Realized a := by
  obtain ⟨n,hn⟩ := h.dyadic hc hm h₀
  induction n with
  | zero => rwa [pow_zero,one_smul] at hn
  | succ n ih =>
    rw [pow_succ',mul_smul,two_smul] at hn
    exact ih (h.halve hc s hn)

end
end CharTwo.AffineGroup.Flag.Data.RootGroups.RootSpaces
