import CharTwo.VertexDirectMultiply

/-!
# Grading-preserving group actions on the Ext groups

The cochain action is the conjugate by the actions on the quotient and
on the resolution. It commutes with all transitions and induces the
existing action on local cohomology.
-/
namespace CharTwo.Canonical.Direct
noncomputable section
set_option autoImplicit false
variable {K R A : Type} [Field K] [CommRing R] [Algebra K R] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {U : IndexedAlgebra K R ℤ} {X : G.AlgebraAction R}
    (h : Graded U X) (g : G.Point K) {m k n : ℕ} {i j p : ℤ}

def onSource (m : ℕ) : Source U m →ₐ[K] Source U m :=
  Ideal.Quotient.liftₐ _ ((quotient U m).comp (X.act g)) (by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    have he := Ideal.mem_map_of_mem (X.act g) ha
    rw [Ideal.map_pow] at he
    exact Ideal.pow_right_mono (h.irrelevant_le g) m he)

theorem onSource_quotient (m : ℕ) (a : R) :
    onSource h g m (quotient U m a) = quotient U m (X.act g a) := rfl

theorem onSource_smul (a : R) (b : Source U m) :
    onSource h g m (a • b) = X.act g a • onSource h g m b := by
  rw [Algebra.smul_def,Algebra.smul_def,map_mul]
  rfl

def conjugate (m n : ℕ) : Module.End K (Maps U m n) where
  toFun z := {
    toFun b := action X g n (z (onSource h g⁻¹ m b))
    map_add' b c := by rw [map_add,map_add,map_add]
    map_smul' a b := by
      rw [onSource_smul,map_smul,action_smul,act_inv_apply]
      rfl }
  map_add' z y := LinearMap.ext fun b => map_add (action X g n) (z _) (y _)
  map_smul' c z := LinearMap.ext fun b => map_smul (action X g n) c (z _)

theorem conjugate_apply (z : Maps U m n) (b : Source U m) :
    conjugate h g m n z b = action X g n (z (onSource h g⁻¹ m b)) := rfl

theorem conjugate_one (z : Maps U m n) :
    conjugate h g m n z 1 = action X g n (z 1) := by rw [conjugate_apply,map_one]

def actChain (m : ℕ) (j : ℤ) : Chain U m m j j where
  map := conjugate h g m
  grade := by
    intro n z hz
    rw [mem_maps,conjugate_one]
    exact h.homogeneous_act g ((mem_maps _).mp hz)
  commute n z := maps_ext (by rw [d_apply,conjugate_one,conjugate_one,d_apply,action_d])

theorem actChain_one (z : Z U m n j) :
    ((actChain h g m j).cycle n z).val 1 = action X g (n+1) (z.val 1) :=
  conjugate_one h g _

def act (h : Graded U X) (m n : ℕ) (j : ℤ) : G.Point K →* Module.End K (Piece U m n j) where
  toFun g := (actChain h g m j).induced n
  map_one' := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
    rw [Chain.induced_ofCycle,one_apply_eq_self]
    apply congrArg (ofCycle U _ _ _)
    exact Subtype.ext (maps_ext ((actChain_one h 1 z).trans (action_one X _ _)))
  map_mul' g k := by
    apply LinearMap.ext
    intro x
    obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
    rw [mul_apply_eq_comp,Chain.induced_ofCycle,Chain.induced_ofCycle,Chain.induced_ofCycle]
    apply congrArg (ofCycle U _ _ _)
    apply Subtype.ext
    apply maps_ext
    rw [actChain_one,actChain_one,actChain_one,action_mul]

theorem act_ofCycle (z : Z U m n j) :
    act h m n j g (ofCycle U m n j z) = ofCycle U m n j ((actChain h g m j).cycle n z) := rfl

theorem transition_act (e : m ≤ k) (x : Piece U m n j) :
    transition U e n j (act h m n j g x) = act h k n j g (transition U e n j x) := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [act_ofCycle,transition_ofCycle,transition_ofCycle,act_ofCycle]
  apply congrArg (ofCycle U _ _ _)
  apply Subtype.ext
  apply maps_ext
  rw [pull_cycle_one,actChain_one,actChain_one,pull_cycle_one]

theorem inclusion_act (x : Piece U m n j) :
    inclusion U m n j (act h m n j g x) = h.localAction g n j (inclusion U m n j x) := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [act_ofCycle,inclusion_ofCycle,inclusion_ofCycle,Graded.localAction_cls]
  exact congrArg (cls U _ _) (Subtype.ext (actChain_one h g z))

theorem act_mul (a : U.space i) (e : i+j = p) (x : Piece U m n j) :
    act h m n p g (multiply m n a e x) =
      multiply m n (⟨X.act g a.val,h g i _ a.property⟩ : U.space i) e (act h m n j g x) := by
  obtain ⟨z,rfl⟩ := ofCycle_surjective U _ _ _ x
  rw [multiply_ofCycle,act_ofCycle,act_ofCycle,multiply_ofCycle]
  apply congrArg (ofCycle U _ _ _)
  apply Subtype.ext
  apply maps_ext
  rw [actChain_one,Chain.cycle_one,scale_apply,Chain.cycle_one,scale_apply,actChain_one,action_smul]

end
end CharTwo.Canonical.Direct
