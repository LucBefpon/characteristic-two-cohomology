import PhaseTwo.MinorRight
import PhaseTwo.MinorLinear
import PhaseTwo.MinorRatio

/-!
# Arbitrary multiples of fundamental weights on the big cell

A lower simple parameter, as opposed to its n-th power, is needed
in the function field when n is divisible by the characteristic.
Recover that parameter by a contraction of the lower radical and the
open cell factorization.
-/
namespace PhaseTwo.Minor
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol CharTwo.Lattice
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {F : G.Flag} {d : F.Data} {a b lam : F.P} {f : A}

open CharTwo.PhaseTwo.AC
variable [IsAlgClosed K]

theorem contract_mul {η : F.Y} {w u : G.Point K} (hw : F.Contracts η w)
    (hc : ∀ z : Kˣ, Commute (F.T.τ (cocharacter η z)) u)
    (f : A) (hf : ∀ (z : Kˣ) (g : G.Point K),
      (F.T.τ (cocharacter η z) * g * (F.T.τ (cocharacter η z))⁻¹).eval f = g.eval f) :
    (w*u).eval f = u.eval f := by
  have h := contract_value hw (G.regularR u f) (by
    intro z g
    rw [← G.regular_apply,G.regular_right,← G.regular_apply (G.regularR u f) g,G.regular_right]
    change (F.T.τ (cocharacter η z) * g * (F.T.τ (cocharacter η z))⁻¹ * u).eval f =
      (g * u).eval f
    rw [mul_assoc _ _ u,(hc z).inv_left.eq,← mul_assoc,mul_assoc _ g,hf])
  rw [← G.regular_one,← G.regular_apply,G.regular_right,G.regular_right,one_mul] at h
  exact h

variable [CharP K 2] [Algebra.FiniteType K A]
    {p : d.RootGroups} {n : ℕ}

theorem simple_formula (red : G.Reductive) (hd : d.Dominant lam) (hf : F.Minor lam f)
    (hp : p.RootSpaces) (ha : a ∈ d.roots) (hs : a ∈ simpleRoots d.roots)
    (hm : Lattice.pair lam (d.coroot a) = 0 ∨ Lattice.pair lam (d.coroot a) = (n : ℤ)) :
    ∃ q : A, ∀ v ∈ F.Uminus, ∀ t : K,
      (v * (p.root a ha).plus.u t).eval f = (1+v.eval q*t)^n := by
  rcases hm with h₀ | h
  · refine ⟨0,fun v hv t => ?_⟩
    obtain ⟨_,he⟩ := minor_simple_cell red hd hf p ha hs (m := 0) h₀ hv
    rw [he,pow_zero,map_zero,zero_mul,add_zero,one_pow]
  obtain ⟨_,hnd⟩ := root_structure K G red F d
  obtain ⟨η,he,ht⟩ := simple_face hp.support hnd hs
  let r := p.root a ha
  obtain ⟨q,hq,hη⟩ := lower_coordinate r.minus (hp.minus_nonzero ha) _ (d.reflection _ ha).1
  refine ⟨q,fun v hv t => ?_⟩
  obtain ⟨c,w,hw,rfl⟩ := lower_retract p ha η he ht hv
  have hc := commute_parameter r.minus (by rw [neg_pair,he,neg_zero] : Lattice.pair (-a) η = 0) c
  have ht' (z : Kˣ) : Commute (F.T.τ (cocharacter η z)) (r.minus.u c * r.plus.u t) :=
    (hc z).mul_right (commute_parameter r.plus he t z)
  rw [contract_mul hw hc q (hη _ he),hq,mul_assoc,
    contract_mul hw ht' f (fun _ => minor_conj red hd hf _)]
  exact minor_rank_one hf r ha h c t

theorem root_ratio (red : G.Reductive) (hd : d.Dominant lam) (hf : F.Minor lam f)
    (hp : p.RootSpaces) (ha : a ∈ d.roots) (hs : a ∈ simpleRoots d.roots)
    (hm : Lattice.pair lam (d.coroot a) = 0 ∨ Lattice.pair lam (d.coroot a) = (n : ℤ))
    (s : K) : Ratio n f (G.rightPull ((p.root a ha).plus.u s) f) := by
  obtain ⟨q,hq⟩ := simple_formula red hd hf hp ha hs hm
  obtain ⟨z,c,hc,hz⟩ := right_regular red d q
  refine ⟨c+z*algebraMap K A s,c,fun h => hc (by rw [h,map_zero]),?_⟩
  let := red.domain
  obtain ⟨rank,_⟩ := root_structure K G red F d
  apply sub_eq_zero.mp
  apply hp.dense_product rank.central
  rintro l hl _ ⟨t,rfl⟩ v hv
  let g := l*F.T.τ t*v
  have hg : g.eval (G.rightPull ((p.root a ha).plus.u s) f) =
      (g*((p.root a ha).plus.u s)).eval f := G.regular_right f ((p.root a ha).plus.u s) g
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,map_add,map_mul,AlgHom.commutes,
    Algebra.algebraMap_self_apply,hg,hz l hl t v hv,hf.at_product hl t hv,sub_eq_zero]
  unfold g
  rw [mul_assoc _ v,mul_assoc l _ (v * _),minor_upper hf hl,minor_torus_left red hd hf,hq v hv]
  rw [mul_comm (character (-lam) t : K),← mul_assoc,← mul_pow]
  congr 2
  ring

end
end PhaseTwo.Minor
