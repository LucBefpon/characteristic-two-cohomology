import CharTwo.LocalTorusDecompose
import CharTwo.SymbolTorusPolynomial

/-!
# Contraction by a cocharacter before a choice of Borel

A point belongs to the contracted subgroup if its conjugates admit
a regular extension to zero with value one. The torus normalizes
this subgroup. Every torus-stable subset containing one and consisting
of such points is connected.
-/
namespace CharTwo.AffineGroup.Torus
open Polynomial CharTwo.Lattice Algebra.TensorProduct
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {G : AffineGroup K A} {r : ℕ}
    (T : G.Torus r) {η : Lattice r} {x y : G.Point K}

def flow (η : Lattice r) (z : Kˣ) : G.Point K →* G.Point K :=
  (conjugate (T.τ (cocharacter η z))⁻¹).point

theorem flow_eq (η : Lattice r) (z : Kˣ) (x : G.Point K) :
    T.flow η z x = T.τ (cocharacter η z) * x * (T.τ (cocharacter η z))⁻¹ := by
  rw [flow,conjugate_at,inv_inv]

theorem flow_one (η : Lattice r) (x : G.Point K) : T.flow η 1 x = x := by
  rw [flow_eq,show cocharacter η (1 : Kˣ) = 1 from funext fun _ => one_zpow _,map_one,
    one_mul,inv_one,mul_one]

theorem flow_reverse (η : Lattice r) (z : Kˣ) : T.flow (-η) z⁻¹ = T.flow η z := by
  have h : cocharacter (-η) z⁻¹ = cocharacter η z := by
    funext i
    rw [cocharacter,cocharacter,Pi.neg_apply,inv_zpow,zpow_neg,inv_inv]
  rw [flow,flow,h]

theorem flow_fixed (η : Lattice r) (z : Kˣ) (hx : x ∈ T.τ.range) : T.flow η z x = x := by
  obtain ⟨t,rfl⟩ := hx
  rw [flow_eq,← map_mul,mul_comm,map_mul,mul_inv_cancel_right]

def Collapses (η : Lattice r) (x : G.Point K) : Prop :=
  ∀ a : A, ∃ p : K[X], p.eval 0 = G.ε a ∧ ∀ z : Kˣ, p.eval (z : K) = (T.flow η z x).eval a

variable {T}

theorem Collapses.mul (h : T.Collapses η x) (k : T.Collapses η y) :
    T.Collapses η (x*y) := by
  intro a
  obtain ⟨S,hS⟩ := TensorProduct.exists_finset (G.Δ a)
  choose p hp ep using h
  choose q hq eq using k
  refine ⟨∑ i ∈ S, p i.1 * q i.2,?_,fun z => ?_⟩
  · have he : G.ε a = ((1 : G.Point K)*1).eval a := by
      rw [one_mul,Point.one_eval,Algebra.algebraMap_self_apply]
    rw [he,Point.mul_eval,hS]
    simp only [eval_finsetSum,eval_mul,hp,hq,map_sum,productMap_apply_tmul,
      Point.one_eval,Algebra.algebraMap_self_apply]
  · rw [map_mul,Point.mul_eval,hS]
    simp only [eval_finsetSum,eval_mul,ep,eq,map_sum,productMap_apply_tmul]

theorem Collapses.inv (h : T.Collapses η x) : T.Collapses η x⁻¹ := by
  intro a
  obtain ⟨p,hp,ep⟩ := h (G.σ a)
  refine ⟨p,?_,fun z => by rw [ep,map_inv,Point.inv_eval]⟩
  have he := Point.inv_eval (1 : G.Point K) a
  rw [inv_one,Point.one_eval,Point.one_eval,Algebra.algebraMap_self_apply,
    Algebra.algebraMap_self_apply] at he
  exact hp.trans he.symm

variable (T)

def rising (η : Lattice r) : Subgroup (G.Point K) where
  carrier := {x | T.Collapses η x}
  one_mem' := fun a => ⟨C (G.ε a),eval_C,fun z => by
    rw [map_one,Point.one_eval,Algebra.algebraMap_self_apply,eval_C]⟩
  mul_mem' := Collapses.mul
  inv_mem' := Collapses.inv

theorem rising_normal (η : Lattice r) : Hull.Normalizes T.τ.range (T.rising η) := by
  intro t ht g hg a
  obtain ⟨p,hp,he⟩ := (show T.Collapses η g from hg) ((conjugate t⁻¹).pull a)
  refine ⟨p,hp.trans (Hom.counit _ _),fun z => ?_⟩
  rw [he,← Hom.point_eval,conjugate_at,inv_inv,map_mul,map_mul,map_inv,T.flow_fixed _ _ ht]

variable [Infinite K]

theorem contracted_connected {S : Set (G.Point K)} (h1 : 1 ∈ S)
    (ht : ∀ t ∈ T.τ.range, ∀ g ∈ S, t*g*t⁻¹ ∈ S) (h : S ⊆ T.rising η) :
    G.Connected S := by
  refine ⟨⟨1,h1⟩,?_⟩
  have go (U V : Set (G.Point K)) (hu : G.Closed U) (hv : G.Closed V) (hc : S ⊆ U ∪ V)
      (ho : 1 ∉ V) : S ⊆ U := by
    intro g hg
    by_contra hn
    obtain ⟨f,hf,hf',hfu⟩ := hu _ hn
    obtain ⟨l,hl,hl',hlv⟩ := hv _ ho
    obtain ⟨a,ha⟩ := hf.represent
    obtain ⟨b,hb⟩ := hl.represent
    obtain ⟨p,_,ep⟩ := (show T.Collapses η g from h hg) a
    obtain ⟨q,hq,eq⟩ := (show T.Collapses η g from h hg) b
    have hz : p*q = 0 := by
      apply poly_units_ext
      intro z
      have hm : T.flow η z g ∈ S := by rw [flow_eq];exact ht _ ⟨_,rfl⟩ _ hg
      rw [eval_mul,ep,eq,← ha,← hb,eval_zero]
      exact mul_eq_zero.mpr ((hc hm).imp (hfu _) (hlv _))
    rcases mul_eq_zero.mp hz with hm|hm
    · apply hf'
      rw [ha,← T.flow_one η g,← ep,hm,eval_zero]
    · apply hl'
      rw [hb,Point.one_eval,Algebra.algebraMap_self_apply,← hq,hm,eval_zero]
  intro U V hu hv hc hd
  by_cases hV : 1 ∈ V
  · apply Or.inr
    exact go _ _ hv hu (fun _ hx => (hc hx).symm) fun hU =>
      Set.notMem_empty _ (hd ▸ (show 1 ∈ S ∩ U ∩ V from ⟨⟨h1,hU⟩,hV⟩))
  exact Or.inl (go _ _ hu hv hc hV)

theorem rising_connected (η : Lattice r) : G.Connected (T.rising η : Set (G.Point K)) :=
  T.contracted_connected (T.rising η).one_mem (T.rising_normal η) (Set.Subset.refl _)

end
end CharTwo.AffineGroup.Torus
