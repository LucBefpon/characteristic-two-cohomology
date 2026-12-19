import CharTwo.SymbolOrbitCancel

/-!
# Multiplicity one and exclusion of double roots

On the negative side, a path with nonzero tangent cannot remain in
the positive Borel. Cancel two such paths and differentiate. The same
argument with a second path reparametrized by the square rules out a
double root, since this path still moves the flag but has zero tangent.
-/
namespace CharTwo.AffineGroup.Flag
open Point CharTwo.Lattice Symbol Polynomial Path
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A] [AddCommGroup V] [Module K V]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a : F.P} {v w : G.lie}

namespace WeightPath

def combination (p : F.WeightPath a v) (q : F.WeightPath a w) (c : K) :
    F.WeightPath a (c • v + w) where
  path := Path.scale p.path c * q.path
  scaled := (p.scaled.scale _).mul q.scaled
  coeff b := by
    rw [(p.scaled.scale _).first_product q.scaled,scale_eval,Arc.coeff_one_comp_mul,p.coeff,q.coeff]
    rfl

theorem square_at (q : F.WeightPath (a+a) w) (t : K) :
    specializeAt t (Point.extend (expand K 2) q.path) = specializeAt (t^2) q.path := by
  apply Point.ext
  apply AlgHom.ext
  intro b
  rw [specializeAt_eval,Point.extend_eval,expand_eq_comp_X_pow,eval_comp,eval_pow,
    eval_X,specializeAt_eval]

def square (q : F.WeightPath (a+a) w) : F.WeightPath a 0 where
  path := Point.extend (expand K 2) q.path
  scaled := {
    center := by rw [square_at,zero_pow (by decide : 2 ≠ 0),q.scaled.center]
    scaling t x := by
      rw [square_at,square_at,q.scaled.scaling,character_add,Units.val_mul,mul_pow,sq (character a t : K)] }
  coeff b := by
    rw [Point.extend_eval,coeff_expand (by decide : 0 < 2),ite_eq_right (by decide : ¬ 2 ∣ 1)]
    rfl

theorem square_moves [IsAlgClosed K] (q : F.WeightPath (a+a) w)
    (h : ¬ ∀ t, specializeAt t q.path ∈ F.plus) :
    ¬ ∀ t, specializeAt t q.square.path ∈ F.plus := by
  intro he
  apply h
  intro t
  obtain ⟨u,rfl⟩ := IsAlgClosed.exists_pow_nat_eq t (by decide : 0 < 2)
  rw [← q.square_at]
  exact he u

theorem moves [Infinite K] (p : F.WeightPath a v) (ha : a ≠ 0) (hv : v ≠ 0) (hn : a ∉ d.roots) :
    ¬ ∀ t, specializeAt t p.path ∈ F.plus :=
  fun h => hn ((d.positive _).mpr ⟨ha,v,p.inside h,hv,p.weight⟩)

end WeightPath

namespace Data.ExtremeOrbit
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] {π : Action K (G.Point K) V}
    {i : F.P} {x : V} (H : d.ExtremeOrbit π i x) (red : G.Reductive)
    (hc : F.T.SelfCentralizing)
include H red hc

theorem dependent (ha : a ∈ d.roots) (p : F.WeightPath (-a) v)
    (q : F.WeightPath (-a) w) (hv : v ≠ 0) (hq : ¬ ∀ t, specializeAt t q.path ∈ F.plus) :
    ∃ c : K, c ≠ 0 ∧ c • v + w = 0 := by
  have hn := (H.support red).signed.asymmetric ha
  have h₀ := neg_ne_zero.mpr ((d.positive _).mp ha).1
  obtain ⟨c,hc',hu⟩ := H.cancel red hc h₀ p.scaled q.scaled (p.moves h₀ hv hn) hq
  exact ⟨c,hc',by_contra fun he => (p.combination q c).moves h₀ he hn hu⟩

theorem negative_spans (ha : a ∈ d.roots) (hv : v ≠ 0)
    (hp : F.T.Weight (-a) v) (hq : F.T.Weight (-a) w) : ∃ c : K, w = c • v := by
  by_cases hw : w = 0
  · exact ⟨0,by rw [zero_smul,hw]⟩
  have hn := (H.support red).signed.asymmetric ha
  have h₀ := neg_ne_zero.mpr ((d.positive _).mp ha).1
  let p := d.weightPath red h₀ hp
  let q := d.weightPath red h₀ hq
  obtain ⟨c,_,he⟩ := H.dependent red hc ha p q hv (q.moves h₀ hw hn)
  exact ⟨-c,by rw [neg_smul];exact eq_neg_of_add_eq_zero_right he⟩

theorem noDouble : d.NoDouble := by
  intro a ha hh
  have h₀ := neg_ne_zero.mpr ((d.positive _).mp ha).1
  have h₁ := neg_ne_zero.mpr ((d.positive _).mp hh).1
  obtain ⟨v,hv,hp⟩ := d.signedRoot_exists ⟨_,negative_signed ha⟩
  obtain ⟨w,hw,hq⟩ := d.signedRoot_exists ⟨_,negative_signed hh⟩
  let p := d.weightPath red h₀ hp
  let q := d.weightPath red h₁ hq
  have he := q.moves h₁ hw ((H.support red).signed.asymmetric hh)
  have hq' : ∃ u : F.WeightPath (-a + -a) w, ¬ ∀ t, specializeAt t u.path ∈ F.plus := by
    rw [← neg_add]
    exact ⟨q,he⟩
  obtain ⟨u,hu⟩ := hq'
  obtain ⟨c,hc',hf⟩ := H.dependent red hc ha p u.square hv (u.square_moves hu)
  rw [add_zero] at hf
  exact (smul_ne_zero hc' hv) hf

end Data.ExtremeOrbit
end
end CharTwo.AffineGroup.Flag
