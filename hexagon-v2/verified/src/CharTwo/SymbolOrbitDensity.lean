import CharTwo.SymbolOrbitSupport

/-!
# A dense triangular set for an extremal orbit

The upper weight paths fix the vector. Lower weight paths contract
for the opposite height. The toral zero-space condition then gives
a dense ordered product of lower, torus, and vector stabilizer.
-/
namespace CharTwo.AffineGroup.Flag
open Point CharTwo.Lattice Symbol Polynomial Path Path.Scaled
open scoped Pointwise
noncomputable section
set_option autoImplicit false

variable {K A V : Type} [Field K] [CommRing A] [Algebra K A]
    [AddCommGroup V] [Module K V] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {π : Action K (G.Point K) V} {i a : F.P} {x : V} {v : G.lie} {P : G.Point K[X]}

theorem WeightPath.along (p : F.WeightPath a v) {S : Set (G.Point K)}
    (h : ∀ t, specializeAt t p.path ∈ S) : Along S v := by
  refine ⟨_,?_,h⟩
  intro z
  have he := RationalPath.First.polynomial (p.path.eval z)
  simp only [specializeAt_eval]
  rwa [p.scaled.zero,p.coeff] at he

theorem Path.Scaled.contracted (h : Scaled F a P) {η : F.Y} (ha : 0 < Lattice.pair a η)
    (t : K) : F.Contracts η (specializeAt t P) := by
  intro b
  refine ⟨(P.eval b).comp (X^(Lattice.pair a η).toNat * C t),?_,fun z => ?_⟩
  · rw [eval_comp,eval_mul,eval_pow,eval_X,zero_pow (by omega),zero_mul,
      ← coeff_zero_eq_eval_zero,h.zero]
  · rw [eval_comp,eval_mul,eval_pow,eval_X,eval_C,← specializeAt_eval,h.scaling,character_pair,
      ← Units.val_pow_eq_pow_val,← zpow_natCast,Int.toNat_of_nonneg ha.le]

namespace Data.ExtremeOrbit
variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    (H : d.ExtremeOrbit π i x) (red : G.Reductive) (hc : F.T.SelfCentralizing)

def descend (d : F.Data) := (F.attracting (-d.twiceRho) : Set (G.Point K))

def stabilizes (π : Action K (G.Point K) V) (x : V) := {g : G.Point K | π g x = x}

def triangular (d : F.Data) (π : Action K (G.Point K) V) (x : V) :=
  descend d * (F.T.τ.range : Set (G.Point K)) * stabilizes π x

omit [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A] in
def paths (d : F.Data) (π : Action K (G.Point K) V) (x : V) : AddSubmonoid G.lie where
  carrier := {v | ∃ b c e, Along (descend d) b ∧ Along (F.T.τ.range : Set (G.Point K)) c ∧
    Along (stabilizes π x) e ∧ b+c+e = v}
  zero_mem' := ⟨0,0,0,Along.zero (F.attracting _).one_mem,Along.zero F.T.τ.range.one_mem,
    Along.zero (show π 1 x = x by rw [map_one,one_apply_eq_self]),by simp⟩
  add_mem' := by
    rintro _ _ ⟨b,c,e,hb,hc,he,rfl⟩ ⟨b',c',e',hb',hc',he',rfl⟩
    refine ⟨_,_,_,hb.add hb' (fun _ h _ k => (F.attracting _).mul_mem h k),
      hc.add hc' (fun _ h _ k => F.T.τ.range.mul_mem h k),he.add he' ?_,?_⟩
    · intro g hg u hu
      change π (g*u) x = x
      rw [map_mul,mul_apply_eq_comp,show π u x = x from hu]
      exact hg
    · rw [add_add_add_comm b b' c c',add_add_add_comm]

include H red hc

theorem admits (hw : F.T.Weight a v) (hv : v ≠ 0) : v ∈ paths d π x := by
  have h₁ : Along (descend d) 0 := Along.zero (F.attracting _).one_mem
  have h₂ : Along (F.T.τ.range : Set (G.Point K)) 0 := Along.zero F.T.τ.range.one_mem
  have h₃ : Along (stabilizes π x) 0 :=
    Along.zero (show π 1 x = x by rw [map_one,one_apply_eq_self])
  by_cases ha : a = 0
  · subst a
    exact ⟨0,v,0,h₁,⟨_,F.T.line_velocity (hc _ hw),fun _ => ⟨_,rfl⟩⟩,h₃,by simp⟩
  let p := d.weightPath red ha hw
  rcases H.support red a ha v hv hw with hp|hm
  · exact ⟨0,0,v,h₁,h₂,p.along (H.fixed_path p.scaled ha (H.positive_pair red hp).le),by simp⟩
  have hh := (H.support red).positive _ hm
  have he : 0 < Lattice.pair a (-d.twiceRho) := by
    simpa only [height,Lattice.pair,Pi.neg_apply,mul_neg,neg_mul] using hh
  exact ⟨v,0,0,p.along (p.scaled.contracted he),h₂,h₃,by simp⟩

theorem directions : G.AllDirections (triangular d π x) := by
  intro v
  obtain ⟨S,u,hu,he⟩ := F.T.ad_expansion v
  have hm : v ∈ paths d π x := by
    rw [← he]
    exact (paths d π x).sum_mem (fun j hj => H.admits red hc (hu j hj).1 (hu j hj).2)
  obtain ⟨b,c,e,hb,hc,hpath,rfl⟩ := hm
  exact (hb.mul hc).mul hpath

end Data.ExtremeOrbit
end
end CharTwo.AffineGroup.Flag
