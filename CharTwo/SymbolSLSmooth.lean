import CharTwo.SymbolSLCoordinates

/-!
# Lifting determinant-one matrices

Lift the entries independently. The determinant of the lift is 1+z
with z in the square-zero kernel, and its inverse is 1−z. Rescaling
a row now gives a determinant-one lift.
-/
namespace CharTwo.SL2
noncomputable section
set_option autoImplicit false
variable {K R S : Type} [Field K] [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]

theorem lift_matrix (p : R →ₐ[K] S) (hp : Function.Surjective p)
    (hz : ∀ x y, p x = 0 → p y = 0 → x * y = 0) (x : Mat S) :
    ∃ y : Mat R, Matrix.SpecialLinearGroup.map p.toRingHom y = x := by
  obtain ⟨a,ha⟩ := hp (x 0 0)
  obtain ⟨b,hb⟩ := hp (x 0 1)
  obtain ⟨c,hc⟩ := hp (x 1 0)
  obtain ⟨e,he⟩ := hp (x 1 1)
  let z := a*e-b*c-1
  have hz' : p z = 0 := by rw [show z = _ from rfl,map_sub,map_sub,map_one,map_mul,map_mul,
    ha,hb,hc,he,determinant,sub_self]
  have hdet : ((1-z)*a)*e-((1-z)*b)*c = 1 := by
    calc
      _ = 1-z*z := by unfold z; ring
      _ = 1 := by rw [hz z z hz' hz',sub_zero]
  refine ⟨matrix _ _ _ _ hdet,Matrix.SpecialLinearGroup.ext _ _ ?_⟩
  intro i j
  change p (matrix _ _ _ _ hdet i j) = _
  fin_cases i <;> fin_cases j
  · change p ((1-z)*a) = x 0 0
    rw [map_mul,map_sub,map_one,hz',sub_zero,one_mul,ha]
  · change p ((1-z)*b) = x 0 1
    rw [map_mul,map_sub,map_one,hz',sub_zero,one_mul,hb]
  · exact hc
  · exact he

theorem smooth (K : Type) [Field K] : (matrices K).Smooth :=
  fun p hp hz x => lift_matrix p hp hz x

end
end CharTwo.SL2
