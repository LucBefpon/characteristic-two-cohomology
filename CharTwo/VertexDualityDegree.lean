import CharTwo.VertexDualityModule

/-!
# The internal degree on ordinary ambient Ext

A homogeneous cochain computes the internal degree of its class.  If
a multiple of the fundamental class admits such a representative, its
multiplier is pure of the corresponding shifted degree.
-/
namespace CharTwo.Canonical.Ambient
noncomputable section
set_option autoImplicit false
variable {K P T ι : Type} [Field K] [CommRing P] [Algebra K P] [CommRing T] [Algebra P T]
    {q : ι → T} {S : Finset ι} {i : ι} {n : ℕ}
    [Algebra K T] [IsScalarTower K P T]
    {U : IndexedAlgebra K P ℤ} {V : IndexedAlgebra K T ℤ}
    (L : Internal U) (M : Internal V)
    (H : Over U V) {j p : ℤ}

theorem project_sub (j : ℤ) (x y : Hom K P T n) :
    project L M H j (x-y) = project L M H j x - project L M H j y := by
  apply by_degree M
  intro a t ht
  rw [project_apply L M H _ _ ht,LinearMap.sub_apply,map_sub,LinearMap.sub_apply,
    project_apply L M H _ _ ht,project_apply L M H _ _ ht]

theorem project_acted {z : Hom K P T n} (hz : HasDegree U V p z) (j : ℤ) (x : T) :
    project L M H j (act x z) = act (M.proj (j-p) x) z := by
  apply by_degree M
  intro a t ht
  obtain ⟨s,hs⟩ := M.decompose x
  rw [project_apply L M H _ _ ht,act_apply,act_apply,←hs,Finset.sum_mul,map_sum,
    map_sum,map_sum,Finset.sum_mul,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Direct.project_pure L (hz _ _ (V.mul (M.homogeneous i x) ht)),M.on_pure (M.homogeneous i x)]
  split
  · rw [ite_eq_left (by omega)]
  rw [ite_eq_right (by omega),zero_mul,map_zero]

theorem project_boundary {z : Hom K P T (n+1)}
    (hz : Boundary (fun _ : Unit => (0 : T)) ∅ z) (j : ℤ) :
    Boundary (fun _ : Unit => (0 : T)) ∅ (project L M H j z) := by
  obtain ⟨b,hb,_,rfl⟩ := hz
  exact ⟨project L M H j b,fun e => by rw [hb e,project_zero],
    by simp [Kills],(project_d L M H j b).symm⟩

def degree (U : IndexedAlgebra K P ℤ) (V : IndexedAlgebra K T ℤ) (n : ℕ) (j : ℤ) :
    Submodule K (Ext K P T n) where
  carrier := {x | ∃ z : extCycles K P T n, HasDegree U V j z.val ∧ cls K P T n z = x}
  zero_mem' := ⟨0,fun _ _ _ => Submodule.zero_mem _,map_zero _⟩
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨x+y,fun l a ha => Submodule.add_mem _ (hx _ _ ha) (hy _ _ ha),map_add _ _ _⟩
  smul_mem' := by
    rintro c _ ⟨x,hx,rfl⟩
    exact ⟨c • x,fun l a ha => Submodule.smul_mem _ c (hx _ _ ha),
      map_smul ((cls K P T n).restrictScalars K) c x⟩

structure Generator (U : IndexedAlgebra K P ℤ) (V : IndexedAlgebra K T ℤ) (n : ℕ) (p : ℤ) where
  z : extCycles K P T n
  pure : HasDegree U V p z.val
  bijective : Function.Bijective (generate z)
  other : ∀ k, k ≠ n → Subsingleton (Ext K P T k)

namespace Generator
variable (D : Generator U V n p)

def equiv : T ≃ₗ[P] Ext K P T n := LinearEquiv.ofBijective _ D.bijective

include L M H in
theorem graded (x : T) :
    D.equiv x ∈ degree U V n j ↔ x ∈ V.space (j-p) := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hb : y - multZ x D.z ∈ extBoundaries K P T n := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change cls K P T n (y - multZ x D.z) = 0
      rw [map_sub,he]
      exact sub_self _
    have hb' := project_boundary L M H ((mem_boundary _).mp hb) j
    change Boundary _ _ (project L M H j (y.val - act x D.z.val)) at hb'
    rw [project_sub,project_pure L M H hy,ite_eq_left rfl,project_acted L M H D.pure] at hb'
    have h := (Submodule.Quotient.mk_eq_zero _).mpr
      ((mem_boundary (y - multZ (M.proj (j-p) x) D.z)).mpr hb')
    change cls K P T n (y - multZ (M.proj (j-p) x) D.z) = 0 at h
    rw [map_sub,he] at h
    exact (M.fixed_iff _ _).mp (D.equiv.injective (sub_eq_zero.mp h)).symm
  intro hx
  exact ⟨multZ x D.z,by
    have e := D.pure.acted hx
    rw [sub_add_cancel] at e
    exact e,rfl⟩

end Generator
end
end CharTwo.Canonical.Ambient
