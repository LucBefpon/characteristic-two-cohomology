import CharTwo.SymbolParityZeta

/-! # Torus elements killing a root commute with the corresponding parameters -/

noncomputable section
namespace CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice
set_option autoImplicit false
variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b c x y : F.P}
variable {R S : Type} [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
open Polynomial

/-- Interpolation in the torus variable suffices even when R has nilpotents. -/
theorem parity_parameter (p : F.Parameter a) (r : K)
    (t : (Hull.scheme F.T.τ.range).Point R) (ht : t.eval (F.T.characterCoord a) = 1) :
    Commute ((Hull.incl F.T.τ.range).point t) (base R (p.u r)) := by
  rw [Commute,SemiconjBy,← mul_inv_eq_iff_eq_mul]
  apply Point.ext
  apply AlgHom.ext
  intro f
  obtain ⟨P,hP⟩ := p.regular f
  let C := Hull.Coord F.T.τ.range
  let g := (Hull.incl F.T.τ.range).point (Hull.scheme F.T.τ.range).generic
  have he : (g * base C (p.u r) * g⁻¹).eval f =
      Polynomial.aeval (F.T.characterCoord a * algebraMap K C r) P := by
    apply F.T.coord_ext
    intro u
    rw [← Point.extend_eval,map_mul,map_mul,map_inv,extend_base,← aeval_algHom_apply,
      map_mul,F.T.chartPoint_eval,AlgHom.commutes,Algebra.algebraMap_self_apply]
    change (F.T.τ u * p.u r * (F.T.τ u)⁻¹).eval f = _
    rw [p.scales,← hP,aeval_def]
    simp
  have hh := congrArg t.eval he
  rw [← Point.extend_eval,map_mul,map_mul,map_inv,extend_base,← aeval_algHom_apply,
    map_mul,ht,one_mul,AlgHom.commutes,aeval_def,eval₂_at_apply,hP] at hh
  exact hh

variable [Infinite K] (d : F.Data)

theorem zeta_parameter (z : rootsOfUnity 2 R) (p : F.Parameter a) (r : K)
    (ha : Even (d.height a)) : Commute (d.zeta R z) (base R (p.u r)) :=
  parity_parameter p r (d.zetaTorus R z) (d.zeta_even z ha)

theorem zeta_torus (z : rootsOfUnity 2 R) (t : TorusPoints K F.rank) :
    Commute (d.zeta R z) (base R (F.T.τ t)) := by
  let s := base R (F.T.chartPoint t)
  have hc : Commute (d.zetaTorus R z) s := by
    apply (F.T.chartEquiv R).injective
    rw [map_mul,map_mul,mul_comm]
  exact hc.map (Hull.incl F.T.τ.range).point

end CharTwo.AffineGroup.Flag.Data
