import PhaseTwo.RepRelativeSpan

/-!
# Generic degree under pullback through an étale point

If the lower algebra in the second extension contains the original lower
algebra and every square in the new upper algebra, a field basis of the
first extension maps to a spanning family of the second.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {B A S C : Type} [CommRing B] [CommRing A] [CommRing S] [CommRing C]
    [IsDomain B] [IsDomain A] [IsDomain S] [IsDomain C]

theorem squares_field {j : S →+* C} (hj : Function.Injective j) (hq : Local.Squares j) :
    Local.Squares (Degree.fieldMap j hj) := by
  intro c
  obtain ⟨x,y,_,rfl⟩ := IsFractionRing.div_surjective C c
  obtain ⟨a,ha⟩ := hq x
  obtain ⟨b,hb⟩ := hq y
  refine ⟨algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b,?_⟩
  rw [map_div₀,Degree.fieldMap_apply,Degree.fieldMap_apply,ha,hb,map_pow,map_pow,div_pow]

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [Algebra K B] [Algebra K A] [Algebra K S] [Algebra K C]
    [Algebra.FiniteType K B] [Algebra.FiniteType K C]
    {x : C →ₐ[K] K}

/-- The generic degree cannot increase under base change to a chart étale at x. -/
theorem relative_degree_le (i : B →ₐ[K] A) (f : A →ₐ[K] C) (j : S →ₐ[K] C)
    (hi : Function.Injective i) (hf : Function.Injective f) (hj : Function.Injective j)
    (hfjet : JetAt f x) (hsq : Local.Squares i.toRingHom)
    (hc : ∀ b, f (i b) ∈ j.range) (hq : Local.Squares j.toRingHom) :
    Degree.degree j.toRingHom hj ≤ Degree.degree i.toRingHom hi := by
  let I := Degree.fieldMap i.toRingHom hi
  let J := Degree.fieldMap j.toRingHom hj
  let F := Degree.fieldMap f.toRingHom hf
  let := I.toAlgebra
  let := J.toAlgebra
  let : Module.Finite (FractionRing B) (FractionRing A) :=
    (Degree.degree_positive _ hi).mp (Degree.degree_pos _ hi (finite_of_squares i hi hsq))
  refine rank_le_image (F := FractionRing B) (H := FractionRing S) F ?_
    (jet_spans hf hfjet (squares_field (j := j.toRingHom) hj hq))
  intro b
  obtain ⟨a,t,_,rfl⟩ := IsFractionRing.div_surjective B b
  obtain ⟨a',ha⟩ := hc a
  obtain ⟨t',ht⟩ := hc t
  refine ⟨algebraMap S (FractionRing S) a' / algebraMap S (FractionRing S) t',?_⟩
  change J _ = F (I _)
  dsimp only [I,J,F]
  rw [map_div₀,map_div₀,map_div₀,Degree.fieldMap_apply,Degree.fieldMap_apply,
    Degree.fieldMap_apply,Degree.fieldMap_apply,Degree.fieldMap_apply,Degree.fieldMap_apply]
  rw [ha,ht]
  rfl

theorem relative_degree (i : B →ₐ[K] A) (f : A →ₐ[K] C) (j : S →ₐ[K] C)
    (hi : Function.Injective i) (hf : Function.Injective f) (hj : Function.Injective j)
    (hfjet : JetAt f x) (hsq : Local.Squares i.toRingHom)
    (hr : j.range = Algebra.adjoin K
      (Set.range (f.comp i) ∪ Set.range fun c : C => c^2)) :
    Degree.degree j.toRingHom hj ≤ Degree.degree i.toRingHom hi := by
  apply relative_degree_le i f j hi hf hj hfjet hsq
  · intro b
    rw [hr]
    exact Algebra.subset_adjoin (Or.inl ⟨b,rfl⟩)
  intro c
  change c^2 ∈ j.range
  rw [hr]
  exact Algebra.subset_adjoin (Or.inr ⟨c,rfl⟩)

end PhaseTwo.Rep
