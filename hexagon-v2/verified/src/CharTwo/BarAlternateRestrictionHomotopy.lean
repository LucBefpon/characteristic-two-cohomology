import CharTwo.BarAlternateRestrictionStep

/-!
# Graded homotopies over a change of scalars

The homogeneous comparison theorem holds for restricted source
complexes, even when scalar restriction does not preserve injectives.
-/

namespace CharTwo.Bar.Alternate.Restriction
noncomputable section
open Resolution
set_option autoImplicit false

variable {K A B : Type} [Field K] [Ring A] [Algebra K A] [Ring B] [Algebra K B]
  {ε : A →ₐ[K] K} {θ : B →ₐ[K] K} (F : A →ₐ[K] B)
  (R : Model θ) (S : Model ε)

variable {F R S} {f g : Map R S} {q n : ℕ}

def Step.extend (t : Step F R S f q 0) (hl : Linear F f)
    (hc : Chain R S f) (hf : Raises R S f q) : (n : ℕ) → Step F R S f q n
  | 0 => t
  | n+1 => ((t.extend hl hc hf n).nextStep hl hc hf).choose

theorem nullhomotopy (hF : ∀ a, θ (F a) = ε a) (hl : Linear F f)
    (hc : Chain R S f) (hf : Raises R S f q) (h : Base R S f) :
    ∃ u : Map R S, Linear F u ∧ HomotopyDegree R S u q ∧
      ∀ x, S.d (u x) + u (R.d x) = f x := by
  obtain ⟨t,ht,ht'⟩ := initial hF hl hf h
  let u := assemble R fun n => (t.extend hl hc hf n).map
  have hu : ∀ n, ∀ x, ∀ hx : x ∈ R.term n, u x = (t.extend hl hc hf n).map ⟨x,hx⟩ :=
    fun n _ hx => assemble_apply R _ n hx
  refine ⟨u,assemble_linear F R _ (fun n => (t.extend hl hc hf n).linear),⟨?_,?_,?_⟩,?_⟩
  · intro x hx hq
    rw [hu 0 _ hx,Step.extend,ht hq]
    rfl
  · intro x hx
    rw [hu 0 _ hx]
    exact ht' _
  · intro n x hx
    rw [hu (n+1) _ hx]
    exact ((t.extend hl hc hf n).nextStep hl hc hf).choose_spec.1 _
  · apply total_ext R (f := (S.d.restrictScalars K).comp u + u.comp (R.d.restrictScalars K))
      (g := f)
    intro n x hx
    change S.d (u x) + u (R.d x) = f x
    rw [hu n _ hx,hu (n+1) _ (R.up n _ hx)]
    have he := ((t.extend hl hc hf n).nextStep hl hc hf).choose_spec.2 ⟨x,hx⟩
    exact (congrArg (S.d ((t.extend hl hc hf n).map ⟨x,hx⟩) + ·) he).trans (add_sub_cancel _ _)

theorem graded_iff (hF : ∀ a, θ (F a) = ε a)
    (hl : Linear F f) (hl' : Linear F g) (hc : Chain R S f) (hc' : Chain R S g)
    (hf : Raises R S f q) (hg : Raises R S g q) :
    GradedHomotopic F R S q f g ↔ Base R S (f-g) := by
  constructor
  · rintro ⟨u,hu,_,he⟩
    refine ⟨hu.onGround hF R.start,fun c => ?_⟩
    let c' : Ground θ := c
    have h := he (R.start c')
    rw [R.d_start,map_zero,add_zero] at h
    exact h
  · exact nullhomotopy hF (hl.sub hl') (hc.sub hc') (hf.sub hg)

namespace Comparison
variable (u v : Comparison F R S)

theorem uniqueness (hF : ∀ a, θ (F a) = ε a) :
    GradedHomotopic F R S 0 u.map v.map := by
  apply (graded_iff hF u.linear v.linear u.chain v.chain u.degree v.degree).mpr
  refine ⟨0,fun c => ?_⟩
  rw [LinearMap.sub_apply,u.start,v.start,sub_self]
  exact map_zero S.d

def onCycle (hF : ∀ a, θ (F a) = ε a) (z : R.Z q) : S.Z q :=
  ⟨u.linear.onGround hF z.val,fun c => u.degree q _ (z.property.1 (retag θ c)),
    fun c => by
      change S.d (u.map (z.val (retag θ c))) = 0
      rw [u.chain _,z.property.2,map_zero]⟩

theorem independent (hF : ∀ a, θ (F a) = ε a) (z : R.Z q) :
    S.classOf q (u.onCycle hF z) = S.classOf q (v.onCycle hF z) := by
  obtain ⟨t,ht,_,he⟩ := u.uniqueness v hF
  apply S.classOf_eq_iff.mpr
  refine ⟨ht.onGround hF z.val,LinearMap.ext fun c => ?_⟩
  have h := he (z.val (retag θ c))
  rw [z.property.2,map_zero,add_zero] at h
  exact h

theorem moves_boundaries (hF : ∀ a, θ (F a) = ε a) (z w : R.Z q)
    (h : R.classOf q z = R.classOf q w) :
    S.classOf q (u.onCycle hF z) = S.classOf q (u.onCycle hF w) := by
  obtain ⟨a,ha⟩ := R.classOf_eq_iff.mp h
  apply S.classOf_eq_iff.mpr
  refine ⟨u.linear.onGround hF a,LinearMap.ext fun c => ?_⟩
  change S.d (u.map (a (retag θ c))) = u.map (z.val (retag θ c)) - u.map (w.val (retag θ c))
  rw [u.chain _,← map_sub]
  exact congrArg u.map (LinearMap.congr_fun ha _)

end Comparison

end
end CharTwo.Bar.Alternate.Restriction
