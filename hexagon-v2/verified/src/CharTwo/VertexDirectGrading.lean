import CharTwo.VertexDirectMaps

/-!
# The quotient grading really is an internal direct sum

Every power of the irrelevant ideal is stable under the projections of
the grading on the ring. Consequently the homogeneous images in each
quotient are the components of an internal grading, including stage zero.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R : Type} [Field K] [CommRing R] [Algebra K R]
    {U : IndexedAlgebra K R ℤ} (L : Internal U) {m : ℕ} {j : ℤ}

theorem proj_power {x : R} (hx : x ∈ (irrelevant U)^m) (j : ℤ) :
    L.proj j x ∈ (irrelevant U)^m := by
  induction m generalizing x j with
  | zero => rw [pow_zero,Ideal.one_eq_top];trivial
  | succ m ih =>
    rw [pow_succ'] at hx ⊢
    refine Submodule.mul_induction_on hx (fun a ha b hb => ?_) (fun x y hx hy => ?_)
    · change a ∈ Submodule.span R {y : R | ∃ i, 0 < i ∧ y ∈ U.space i} at ha
      induction ha using Submodule.span_induction generalizing b with
      | mem a ha =>
        obtain ⟨i,hi,ha⟩ := ha
        rw [L.times ha]
        exact Ideal.mul_mem_mul (Ideal.subset_span ⟨i,hi,ha⟩) (ih hb _)
      | zero => rw [zero_mul,map_zero];exact Submodule.zero_mem _
      | add a c _ _ h h' =>
        rw [add_mul,map_add]
        exact Submodule.add_mem _ (h b hb) (h' b hb)
      | smul c a _ h =>
        rw [smul_eq_mul,mul_comm c a,mul_assoc]
        exact h (c*b) (Ideal.mul_mem_left _ _ hb)
    rw [map_add]
    exact Submodule.add_mem _ hx hy

def component (m : ℕ) (j : ℤ) : Module.End K (Source U m) :=
  (((irrelevant U)^m : Ideal R).restrictScalars K).liftQ
    ((quotient U m).toLinearMap.comp ((U.space j).subtype.comp (L.projection j))) (by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (proj_power L hx j))

theorem component_apply (m : ℕ) (j : ℤ) (x : R) :
    component L m j (quotient U m x) = quotient U m (L.proj j x) := rfl

def internal (m : ℕ) : Internal (grading U m) where
  proj i := (component L m i).toAddMonoidHom
  homogeneous i x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
    exact ⟨L.proj i a,L.homogeneous i a,rfl⟩
  on_pure := by
    intro i x hx j
    obtain ⟨a,ha,rfl⟩ := hx
    change quotient U m (L.proj j a) = if j = i then quotient U m a else 0
    rw [L.on_pure ha]
    split <;> simp
  decompose x := by
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ x
    obtain ⟨s,hs⟩ := L.decompose a
    refine ⟨s,?_⟩
    have he := congrArg (quotient U m) hs
    rw [map_sum] at he
    exact he
  multiply := (grading U m).mul
  scalar c := ⟨algebraMap K R c,L.scalar c,(quotient U m).commutes c⟩
  positive := by
    rintro i _ hi ⟨a,ha,rfl⟩
    rw [L.positive hi ha,map_zero]

end
end CharTwo.Canonical.Direct
