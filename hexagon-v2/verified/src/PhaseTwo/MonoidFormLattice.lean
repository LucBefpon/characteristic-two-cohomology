import Mathlib.LinearAlgebra.FreeModule.PID
import CharTwo.Lattice
import CharTwo.ScalarExtension
import CharTwo.RootData

/-! # A section on a lattice submonoid by passing to the group of differences -/
namespace PhaseTwo.MonoidForm
noncomputable section
open CharTwo AddMonoidAlgebra
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 550000

variable {n : ℕ} {M : AddSubmonoid (Lattice n)}

variable {C : Type} [AddCommGroup C]
  (P : M → C → Prop) (h0 : P 0 0)
  (ha : ∀ {m m' : M} {c c' : C}, P m c → P m' c' → P (m+m') (c+c'))

include h0 ha in
def differences : AddSubgroup (Lattice n × C) where
  carrier := {z | ∃ (a b : M) (u v : C), P a u ∧ P b v ∧
    z = (a.val,u) - (b.val,v)}
  zero_mem' := ⟨0,0,0,0,h0,h0,(sub_self _).symm⟩
  add_mem' := by
    rintro _ _ ⟨a,b,u,v,hu,hv,rfl⟩ ⟨a',b',u',v',hu',hv',rfl⟩
    refine ⟨a+a',b+b',u+u',v+v',ha hu hu',ha hv hv',?_⟩
    exact sub_add_sub_comm _ _ _ _
  neg_mem' := by
    rintro _ ⟨a,b,u,v,hu,hv,rfl⟩
    exact ⟨b,a,v,u,hv,hu,neg_sub _ _⟩

theorem graph_split (U : AddSubgroup (Lattice n × C)) (M : AddSubmonoid (Lattice n))
    (h : ∀ m : M, ∃ c : C, (m.val,c) ∈ U) :
    ∃ t : M →+ C, ∀ m : M, (m.val,t m) ∈ U := by
  let D := U.toIntSubmodule
  let f : D →ₗ[ℤ] Lattice n := (LinearMap.fst _ _ _).comp D.subtype
  let g : D →ₗ[ℤ] C := (LinearMap.snd _ _ _).comp D.subtype
  have hm (m : M) : m.val ∈ f.range := by
    obtain ⟨c,hc⟩ := h m
    exact ⟨⟨(m.val,c),hc⟩,rfl⟩
  let i : M →+ f.range := {
    toFun m := ⟨m.val,hm m⟩
    map_zero' := rfl
    map_add' _ _ := rfl }
  obtain ⟨s,hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr f.surjective_rangeRestrict)
  refine ⟨(g.comp s).toAddMonoidHom.comp i,fun m => ?_⟩
  have he : f (s (i m)) = m.val := congrArg Subtype.val (LinearMap.congr_fun hs (i m))
  change (m.val,g (s (i m))) ∈ U
  rw [← he]
  exact (s (i m)).property

include h0 ha in
theorem multiplicative_choice (hl : ∀ m, ∃ c, P m c)
    (hs : ∀ {a b : M} {c v : C}, P (a+b) (c+v) → P b v → P a c) :
    ∃ t : M →+ C, ∀ m, P m (t m) := by
  have hh (m : M) : ∃ c : C, (m.val,c) ∈ differences P h0 ha := by
    obtain ⟨c,hc⟩ := hl m
    exact ⟨c,m,0,c,0,hc,h0,(sub_zero _).symm⟩
  obtain ⟨t,ht⟩ := graph_split (differences P h0 ha) M hh
  refine ⟨t,fun m => ?_⟩
  obtain ⟨a,b,u,v,hu,hv,he⟩ := ht m
  have hj : m + b = a := Subtype.ext (eq_sub_iff_add_eq.mp (congrArg Prod.fst he))
  have hk : t m + v = u := eq_sub_iff_add_eq.mp (congrArg Prod.snd he)
  exact hs (show P (m+b) (t m + v) by rwa [hj,hk]) hv

end
end PhaseTwo.MonoidForm
