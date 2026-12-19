import CharTwo.PerpTorus

/-!
# The integral cocharacter lattice and changes of torus coordinates

Every regular group map from a split torus to the chosen subgroup
is induced by a unique integral character map. In particular the
cocharacter coordinates parametrize all regular one-parameter subgroups.
-/

namespace CharTwo
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A}
    {r s : ℕ}

namespace Lattice

theorem laurent_unit [Infinite K] (f : TorusPoints K s →* Kˣ) (S : Finset (Lattice s))
    (c : Lattice s → K) (h : ∀ u, (f u : K) = ∑ i ∈ S, c i * (character i u : K)) :
    ∃ b, ∀ t, f t = character b t := by
  have he (u) : ∑ i ∈ S, (character i u : K) • c i = (f u : K) := by
    rw [h]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  obtain ⟨i,hi,hc⟩ : ∃ i ∈ S, c i ≠ 0 := by
    by_contra! hz
    have hk := h 1
    rw [map_one,Units.val_one,Finset.sum_eq_zero (fun j hj => by rw [hz j hj,zero_mul])] at hk
    exact one_ne_zero hk
  refine ⟨i,fun t => Units.ext (mul_right_cancel₀ hc ?_)⟩
  apply coefficient_eq (K := K) S (fun j => (f t : K)*c j)
    (fun j => (character j t : K)*c j) _ i hi
  intro u
  calc
    _ = (f t : K) * ∑ j ∈ S, (character j u : K) • c j := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ = ↑(f (u*t)) := by rw [he,map_mul,Units.val_mul,mul_comm]
    _ = _ := by
      rw [← he]
      exact Finset.sum_congr rfl fun _ _ => by rw [character_mul,Units.val_mul,mul_smul]; rfl

theorem map_unique [Infinite K] {f g : Lattice r →ₗ[ℤ] Lattice s}
    (h : ∀ t, pullPoints K f t = pullPoints K g t) : f = g := by
  apply LinearMap.ext
  intro a
  by_contra hn
  obtain ⟨t,ht⟩ := Lattice.separate (K := K) hn
  exact ht (by rw [← character_pull,← character_pull,h])

theorem dual_pair (f : Lattice r →ₗ[ℤ] Lattice s) (a : Lattice r) (b : Lattice s) :
    pair a (dualMap f b) = pair (f a) b := by
  conv_rhs => rw [← sum_unit a,map_sum]
  rw [sum_pair]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_pair]; rfl

end Lattice

namespace AffineGroup.Torus
variable (T : G.Torus r)

/-- The lattice map is contravariant, by pullback of characters. -/
theorem laurent_map [Infinite K] (τ : TorusPoints K s →* G.Point K)
    (h : LaurentFamily τ) (ht : τ.range ≤ T.τ.range) :
    ∃! f : Lattice r →ₗ[ℤ] Lattice s, ∀ t, τ t = T.τ (pullPoints K f t) := by
  choose q hq using fun t => MonoidHom.mem_range.mp (ht (show τ t ∈ τ.range from ⟨t,rfl⟩))
  let e : TorusPoints K s →* TorusPoints K r := {
    toFun := q
    map_one' := T.injective (by rw [hq,map_one,map_one])
    map_mul' t u := T.injective (by rw [map_mul,hq,hq,hq,map_mul]) }
  have hp (a : Lattice r) : ∃ b, ∀ t, character a (e t) = character b t := by
    let z : TorusPoints K s →* Kˣ := {
      toFun t := character a (e t)
      map_one' := by rw [map_one,character_one]
      map_mul' t u := by rw [map_mul,character_mul] }
    obtain ⟨x,hx⟩ := T.character_regular a
    obtain ⟨S,c,hS⟩ := h x
    exact laurent_unit z S c (fun t => by
      change (character a (q t) : K) = _
      rw [← hx,hq,hS])
  choose f hf using hp
  let l : Lattice r →ₗ[ℤ] Lattice s := {
    toFun := f
    map_add' a b := by
      by_contra hn
      obtain ⟨t,ht'⟩ := Lattice.separate (K := K) hn
      exact ht' (by rw [← hf,character_add,character_add,hf,hf])
    map_smul' k a := by
      change f (k • a) = k • f a
      by_contra hn
      obtain ⟨t,ht'⟩ := Lattice.separate (K := K) hn
      exact ht' (by rw [← hf,character_smul,character_smul,hf]) }
  have hl (t : TorusPoints K s) : τ t = T.τ (pullPoints K l t) := by
    rw [← hq]
    apply congrArg T.τ
    funext i
    exact (character_unit (e t) i).symm.trans (hf (unitVector i) t)
  exact ⟨l,hl,fun _ h' => map_unique (K := K) fun t => T.injective ((h' t).symm.trans (hl t))⟩

def cocharHom (y : Lattice r) : Kˣ →* G.Point K where
  toFun z := T.τ (cocharacter y z)
  map_one' := by
    rw [show cocharacter y (1 : Kˣ) = 1 from funext fun _ => one_zpow _,map_one]
  map_mul' z w := by
    rw [show cocharacter y (z*w) = cocharacter y z * cocharacter y w from
      funext fun _ => mul_zpow _ _ _,map_mul]

def onLine (p : Kˣ →* G.Point K) : TorusPoints K 1 →* G.Point K where
  toFun z := p (z 0)
  map_one' := map_one p
  map_mul' z w := map_mul p (z 0) (w 0)

theorem cochar_regular (y : Lattice r) : LaurentFamily (onLine (T.cocharHom y)) := by
  let f : Lattice r →ₗ[ℤ] Lattice 1 := {
    toFun a _ := Lattice.pair a y
    map_add' a b := funext fun _ => add_pair _ _ _
    map_smul' n a := funext fun _ => smul_pair _ _ _ }
  have he : onLine (T.cocharHom y) = T.τ.comp (pullPoints K f) := by
    apply MonoidHom.ext
    intro t
    change T.τ (cocharacter y (t 0)) = T.τ (pullPoints K f t)
    apply congrArg T.τ
    funext i
    change (t 0) ^ y i = ∏ j, t j ^ Lattice.pair (unitVector i) y
    have hc : Lattice.pair (unitVector i) y = y i := by
      rw [← pair_unit y i]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [Fin.prod_univ_one,hc]
  rw [he]
  exact T.restrict_laurent f

theorem cochar_injective [Infinite K] : Function.Injective T.cocharHom := by
  intro v w h
  funext i
  apply sub_eq_zero.mp
  apply powers_separate (K := K)
  intro z
  have he : cocharacter v z = cocharacter w z := T.injective (DFunLike.congr_fun h z)
  rw [zpow_sub,show z^(v i) = z^(w i) from congrFun he i,mul_inv_cancel]

theorem cocharacters [Infinite K] (p : Kˣ →* G.Point K)
    (h : LaurentFamily (onLine p)) (ht : p.range ≤ T.τ.range) :
    ∃! y : Lattice r, p = T.cocharHom y := by
  obtain ⟨f,hf,-⟩ := T.laurent_map (onLine p) h (by
    rintro _ ⟨t,rfl⟩
    exact ht ⟨t 0,rfl⟩)
  let y : Lattice r := fun i => f (unitVector i) 0
  have he : p = T.cocharHom y := by
    apply MonoidHom.ext
    intro z
    refine (hf (fun _ => z)).trans (congrArg T.τ ?_)
    funext i
    change (∏ j, z ^ f (unitVector i) j) = z ^ y i
    rw [Fin.prod_univ_one]
  exact ⟨y,he,fun _ h' => T.cochar_injective (h'.symm.trans he)⟩

end AffineGroup.Torus
end
end CharTwo
