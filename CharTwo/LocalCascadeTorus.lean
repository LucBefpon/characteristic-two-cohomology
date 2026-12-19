import CharTwo.LocalOrbitFamily

/-!
# Independent scalings and specialization of the cascade vector

The recursive definition of the cascade already makes the coroot
pairing matrix triangular, with all diagonal entries two. This
suffices for independent scaling on geometric points. The argument
does not replace the torus lattice by a simply connected lattice.
-/

namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

namespace Lattice
variable {r : ℕ} {K : Type} [Field K] [IsAlgClosed K]

theorem unit_power (n : ℤ) (hn : 0 < n) (c : Kˣ) : ∃ t : Kˣ, t ^ n = c := by
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq (c : K) (show 0 < n.toNat by omega)
  have hne : u ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : n.toNat ≠ 0)] at hu
    exact c.ne_zero hu.symm
  refine ⟨Units.mk0 u hne, Units.ext ?_⟩
  rw [← Int.toNat_of_nonneg hn.le,zpow_natCast,Units.val_pow_eq_pow_val]
  exact hu

theorem onto {a : Lattice r} (ha : a ≠ 0) (c : Kˣ) :
    ∃ t : TorusPoints K r, character a t = c := by
  obtain ⟨v,b,hb,hp,_⟩ := exposes ({a} : Finset (Lattice r)) ⟨a,Finset.mem_singleton_self _,ha⟩
  obtain rfl := Finset.mem_singleton.mp hb
  obtain ⟨u,hu⟩ := unit_power _ hp c
  exact ⟨cocharacter v u,(character_pair _ _ _).trans hu⟩

theorem Cascade.torus_onto {coroot : Lattice r → Lattice r} {S C : Finset (Lattice r)}
    (h : Cascade coroot S C) (hp : ∀ a ∈ S, pair a (coroot a) = 2) (g : Lattice r → Kˣ) :
    ∃ t : TorusPoints K r, ∀ a ∈ C, character a t = g a := by
  induction h with
  | empty => exact ⟨1,by simp⟩
  | @step S C a high rest ih =>
    obtain ⟨t,ht⟩ := ih fun b hb => hp b (Finset.mem_filter.mp hb).1
    obtain ⟨u,hu⟩ := unit_power 2 (by decide) ((character a t)⁻¹ * g a)
    refine ⟨t * cocharacter (coroot a) u,fun b hb => ?_⟩
    rw [character_mul,character_pair]
    rcases Finset.mem_insert.mp hb with rfl | hb
    · rw [hp _ high.1,hu,mul_inv_cancel_left]
    · rw [(Finset.mem_filter.mp (rest.subset hb)).2,zpow_zero,mul_one,ht b hb]

end Lattice

namespace AffineGroup
variable {K A : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {r : ℕ}

theorem Torus.RootVector.scale {T : G.Torus r} {x : G.lie} (h : T.RootVector x)
    {c : K} (hc : c ≠ 0) : ∃ t : TorusPoints K r, localAd (T.τ t) x = c • x := by
  obtain ⟨a,ha,hx⟩ := h.2
  obtain ⟨t,ht⟩ := Lattice.onto ha (Units.mk0 c hc)
  refine ⟨t,?_⟩
  rw [hx,ht]
  rfl

namespace Flag.Data
variable (d : F.Data)

/-- The summands are indexed by the positive cascade roots and have
the corresponding negative weights. -/
structure CascadeVector (x : G.lie) (v : F.P → G.lie) : Prop where
  weight : ∀ i ∈ d.cascade, F.T.Weight (-i) (v i)
  sum : ∑ i ∈ d.cascade, v i = x

namespace CascadeVector
variable {d} {x : G.lie} {v : F.P → G.lie} (h : d.CascadeVector x v)
include h

theorem translate (c : F.P → Kˣ) :
    ∃ t : TorusPoints K F.rank, localAd (F.T.τ t) x = ∑ i ∈ d.cascade, (c i : K) • v i := by
  obtain ⟨t,ht⟩ := d.recursion.torus_onto (fun i hi => (d.reflection i hi).1) (fun i => (c i)⁻¹)
  refine ⟨t,?_⟩
  rw [← h.sum,map_sum]
  exact Finset.sum_congr rfl fun i hi => by rw [h.weight i hi,character_neg,ht i hi,inv_inv]

variable [CharP K 2] [Algebra.FiniteType K A] [IsReduced A]

theorem lies (hx : G.rsq x = 0) {a : F.P} (ha : a ∈ d.cascade) :
    ∃ hy : G.rsq (v a) = 0, LiesOn (orbitFamily x hx) (v a) hy := by
  let n (i : F.P) : ℕ := if i = a then 0 else 1
  have he (t : K) (ht : t ≠ 0) :
      ∃ g : G.Point K, (∑ i ∈ d.cascade, t^(n i) • v i) = localAd g x := by
    obtain ⟨u,hu⟩ := h.translate (fun i => (Units.mk0 t ht)^(n i))
    refine ⟨F.T.τ u,?_⟩
    rw [hu]
    simp only [Units.val_pow_eq_pow_val,Units.val_mk0]
  have hz (t : K) (ht : t ≠ 0) : G.model.law.sq (∑ i ∈ d.cascade, t^(n i) • v i) = 0 := by
    obtain ⟨g,hg⟩ := he t ht
    rw [hg]
    exact G.model_zero _ (by rw [localAd_sq,hx,map_zero])
  let C := G.model.law.face d.cascade v n hz
  have h₀ : C.w 0 = v a :=
    Local.Law.face_zero hz ha (by simp [n]) (fun i _ hi => by simp [n,hi])
  have hy : G.rsq (v a) = 0 := (G.model_rsq (v a)).symm.trans (by
    rw [← h₀]
    exact C.zero 0)
  refine ⟨hy,LiesOn.specialize C h₀ ?_⟩
  intro t ht p hp
  obtain ⟨g,hg⟩ := he t ht
  change G.model.atVector (∑ i ∈ d.cascade, t^(n i) • v i) p = 0
  rw [hg]
  exact (orbitFamily_vanish x hx _).mp hp g

end CascadeVector
end Flag.Data
end AffineGroup
end
end CharTwo
