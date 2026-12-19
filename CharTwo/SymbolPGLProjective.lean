import CharTwo.SymbolPGLInvariants

/-!
# Finite projectivity of the central cover

The three generators 1,a,b admit a dual frame over the even ring.
The determinant relation supplies the decomposition of the odd part.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
variable (K : Type) [Field K] [CharP K 2]
attribute [local instance] SL2.coord_char

def project : A K →ₗ[B K] B K where
  toFun z := ⟨z - odd K z,(decompose K z).1⟩
  map_add' z w := Subtype.ext (by
    change z+w - odd K (z+w) = z-odd K z + (w-odd K w)
    rw [map_add,add_sub_add_comm])
  map_smul' r z := Subtype.ext (by
    change incl K r * z - odd K (incl K r * z) = incl K r * (z - odd K z)
    rw [odd_mul,odd_even,mul_zero,add_zero,mul_sub])

theorem project_incl (z : B K) : project K (incl K z) = z :=
  Subtype.ext (show incl K z - odd K (incl K z) = incl K z by rw [odd_even,sub_zero])

theorem project_one : project K 1 = 1 := project_incl K 1

theorem project_x (i : I) (z : A K) :
    incl K (project K (x K i * z)) = x K i * odd K z := by
  change x K i * z - odd K (x K i * z) = _
  rw [odd_mul,odd_x,mul_comm z,add_comm,mul_comm (x K i) z,sub_add_cancel_left,CharTwo.neg_eq]

def elt (n : Fin 3) : A K := ![1,SL2.a K,SL2.b K] n

def mulBy (y : A K) : A K →ₗ[B K] A K where
  toFun z := y*z
  map_add' := mul_add y
  map_smul' r z := show y * (incl K r * z) = incl K r * (y * z) from mul_left_comm _ _ _

def coeff (n : Fin 3) : A K →ₗ[B K] B K :=
  ![project K, (project K).comp (mulBy K (SL2.e K)),
    (project K).comp (mulBy K (SL2.c K))] n

theorem dual_frame (z : A K) : ∑ i, coeff K i z • elt K i = z := by
  rw [Fin.sum_univ_three]
  change incl K (project K z) * 1 + incl K (project K (x K ie * z)) * SL2.a K +
    incl K (project K (x K ic * z)) * SL2.b K = z
  rw [project_x,project_x,mul_one]
  have hd := SL2.det_relation K
  rw [CharTwo.sub_eq_add] at hd
  change z - odd K z + SL2.e K * odd K z * SL2.a K + SL2.c K * odd K z * SL2.b K = z
  rw [mul_comm _ (SL2.a K),mul_comm _ (SL2.b K),←mul_assoc,←mul_assoc,add_assoc,←add_mul,
    hd,one_mul,sub_add_cancel]

def combine : (Fin 3 → B K) →ₗ[B K] A K where
  toFun z := ∑ i, z i • elt K i
  map_add' z w := by simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r z := by simp only [Pi.smul_apply,smul_assoc,RingHom.id_apply,Finset.smul_sum]

theorem combine_split : (combine K).comp (LinearMap.pi (coeff K)) = LinearMap.id :=
  LinearMap.ext (dual_frame K)

theorem finite : Module.Finite (B K) (A K) :=
  Module.Finite.of_surjective (combine K) fun z => ⟨fun i => coeff K i z,dual_frame K z⟩

theorem projective : Module.Projective (B K) (A K) :=
  Module.Projective.of_split _ _ (combine_split K)

omit [CharP K 2] in
theorem presented : Algebra.FinitePresentation (B K) (A K) := by
  let := finite_type K
  let := SL2.finite_type K
  let := Algebra.FiniteType.isNoetherianRing K (B K)
  exact Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType K (B K) (A K))

end
end CharTwo.PGL2
