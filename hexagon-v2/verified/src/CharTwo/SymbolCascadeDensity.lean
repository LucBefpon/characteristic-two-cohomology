import CharTwo.SymbolAllDirections

/-!
# Density of the product of the two unipotent sets and the torus

The product admits rational curves in every direction. Its density
follows from the adic separation test. The resulting ordinary data
use the prescribed root parameters and the ordered cascade product.
-/
namespace CharTwo.AffineGroup
open Symbol Symbol.Integral
noncomputable section
set_option autoImplicit false

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
  {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

def Along (S : Set (G.Point K)) (v : G.lie) : Prop :=
  ∃ f : K → G.Point K, HasVelocity f v ∧ ∀ t, f t ∈ S

namespace Along
variable {S : Set (G.Point K)} {v w : G.lie}

theorem zero (h : 1 ∈ S) : Along S 0 := ⟨_,HasVelocity.one G,fun _ => h⟩

theorem add (x : Along S v) (y : Along S w) (mul : ∀ u ∈ S, ∀ v ∈ S, u*v ∈ S) :
    Along S (v+w) := by
  obtain ⟨_,hf,hs⟩ := x
  obtain ⟨_,hg,ht⟩ := y
  exact ⟨_,hf.mul hg,fun t => mul _ (hs t) _ (ht t)⟩

end Along

namespace Flag.Data.RootGroups.RootSpaces
variable [Infinite K] [CharP K 2] [Algebra.FiniteType K A] {p : d.RootGroups}
  (h : p.RootSpaces) (hc : F.T.SelfCentralizing)
include h

theorem upper_mul (u : G.Point K) (hu : u ∈ F.U) (v : G.Point K) (hv : v ∈ F.U) :
    u*v ∈ F.U :=
  let k := (p.contracts h.support.positive).upper
  ⟨F.plus.mul_mem hu.1 hv.1,((k u hu).mul (k v hv)).unipotent d⟩

theorem lower_mul (u : G.Point K) (hu : u ∈ F.Uminus) (v : G.Point K) (hv : v ∈ F.Uminus) :
    u*v ∈ F.Uminus := by
  have h₂ : ∀ x ∈ F.Uminus, p.n*x*p.n⁻¹ ∈ F.U := by
    intro x hx
    simpa only [(h.support.strong p).n_inv] using h.lower hx
  have he := h.upper (h.upper_mul _ (h₂ _ hu) _ (h₂ _ hv))
  simpa only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] using he

def directions (h : p.RootSpaces) : AddSubmonoid G.lie where
  carrier := {v | ∃ x y z : G.lie, Along F.U x ∧ Along (F.T.τ.range : Set (G.Point K)) y ∧
    Along F.Uminus z ∧ x+y+z = v}
  zero_mem' := ⟨0,0,0,Along.zero (unipotents_one F.plus),Along.zero F.T.τ.range.one_mem,
    Along.zero (unipotents_one F.minus),by simp⟩
  add_mem' := by
    rintro _ _ ⟨x,y,z,hx,hy,hz,rfl⟩ ⟨x',y',z',hx',hy',hz',rfl⟩
    refine ⟨_,_,_,hx.add hx' h.upper_mul,
      hy.add hy' (fun _ hu _ hv => F.T.τ.range.mul_mem hu hv),hz.add hz' h.lower_mul,?_⟩
    rw [add_add_add_comm x x' y y',add_add_add_comm]

include hc

theorem weight_admits {i : F.P} {v : G.lie} (hw : F.T.Weight i v) (hv : v ≠ 0) :
    v ∈ h.directions := by
  by_cases hi : i = 0
  · subst i
    exact ⟨0,v,0,Along.zero (unipotents_one F.plus),
      ⟨_,F.T.line_velocity (hc _ hw),fun _ => ⟨_,rfl⟩⟩,
      Along.zero (unipotents_one F.minus),by simp⟩
  rcases h.support i hi v hv hw with hp|hm
  · obtain ⟨c,rfl⟩ := h.plus i hp v hw
    exact ⟨_,0,0,⟨_,HasVelocity.parameter (p.root i hp).plus c,
      fun t => (p.root i hp).positive _⟩,Along.zero F.T.τ.range.one_mem,
      Along.zero (unipotents_one F.minus),by simp⟩
  · obtain ⟨c,rfl⟩ := h.minus (-i) hm v (by rwa [neg_neg])
    exact ⟨0,0,_,Along.zero (unipotents_one F.plus),Along.zero F.T.τ.range.one_mem,
      ⟨_,HasVelocity.parameter (p.root (-i) hm).minus c,fun t => (p.root (-i) hm).negative _⟩,
      by simp⟩

theorem directions_all :
    G.AllDirections {g | ∃ u ∈ F.U, ∃ t ∈ F.T.τ.range, ∃ v ∈ F.Uminus, u*t*v = g} := by
  intro v
  obtain ⟨S,w,hw,he⟩ := F.T.ad_expansion v
  have hm : v ∈ h.directions := by
    rw [← he]
    exact h.directions.sum_mem (fun i hi => h.weight_admits hc (hw i hi).1 (hw i hi).2)
  obtain ⟨x,y,z,⟨_,hx,hf⟩,⟨_,hy,hg⟩,⟨_,hz,hk⟩,rfl⟩ := hm
  exact ⟨_,(hx.mul hy).mul hz,fun t => ⟨_,hf t,_,hg t,_,hk t,rfl⟩⟩

variable [IsDomain A]

theorem dense_product : F.DenseProduct := by
  intro z hz
  apply (h.directions_all hc).dense
  rintro _ ⟨u,hu,t,ht,v,hv,rfl⟩
  exact hz u hu t ht v hv

variable {B L ι : Type} [CommRing B] [Algebra ℚ B] [AddCommGroup L]
  {H : AffineGroup ℚ B} {S : H.Torus F.rank} {D : Model K L B A ι}
  (gen : F.Generated) (model : IntegralHopf D S F.T) (weyl : d.WeylInput S)

def fromWeyl : d.OrdinaryData :=
  h.ordinary gen (h.dense_product hc) model weyl

theorem fromWeyl_n : (h.fromWeyl hc gen model weyl).representative.n = p.n := rfl

theorem fromWeyl_parameters : (h.fromWeyl hc gen model weyl).parameters = p := rfl

end Flag.Data.RootGroups.RootSpaces
end
end CharTwo.AffineGroup
