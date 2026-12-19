import CharTwo.ExampleCoupledInvariants
import CharTwo.SymbolPGLCover

/-!
# Finite projectivity and faithful flatness of `Coupled.Coord K → A2 K`

Using the determinant relation `a₁ e₁ - b₁ c₁ = 1` in the first factor,
the three generators `1, a₁, b₁` form an explicit dual frame for
`SL2.Coord K ⊗[K] SL2.Coord K` over `Coupled.Coord K`. This immediately
implies finite projectivity, finite presentation, and faithful flatness.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

variable (K : Type) [Field K] [CharP K 2]

def project : A2 K →ₗ[Coord K] Coord K where
  toFun z := ⟨z - odd K z, (decompose K z).1⟩
  map_add' z w := Coord.ext K (by
    change z + w - odd K (z + w) = z - odd K z + (w - odd K w)
    rw [map_add, add_sub_add_comm])
  map_smul' r z := Coord.ext K (by
    change incl K r * z - odd K (incl K r * z) = incl K r * (z - odd K z)
    rw [odd_mul, odd_even]
    ring)

theorem project_incl (z : Coord K) : project K (incl K z) = z :=
  Coord.ext K (show incl K z - odd K (incl K z) = incl K z by rw [odd_even, sub_zero])

theorem project_one : project K 1 = 1 := project_incl K 1

theorem project_gen (g : GenIdx) (z : A2 K) :
    incl K (project K (gen K g * z)) = gen K g * odd K z := by
  change gen K g * z - odd K (gen K g * z) = _
  rw [odd_mul, odd_gen]
  have h0 : gen K g * odd K z + gen K g * odd K z = 0 := twice K _
  have h1 : gen K g * z - (gen K g * odd K z + z * gen K g) = -(gen K g * odd K z) := by ring
  rw [h1]
  exact neg_eq_iff_add_eq_zero.mpr h0

def elt (n : Fin 3) : A2 K := ![1, a1 K, b1 K] n

def mulBy (y : A2 K) : A2 K →ₗ[Coord K] A2 K where
  toFun z := y * z
  map_add' x w := by ring
  map_smul' r z := by change y * (incl K r * z) = incl K r * (y * z); ring

def coeff (n : Fin 3) : A2 K →ₗ[Coord K] Coord K :=
  ![project K, (project K).comp (mulBy K (e1 K)), (project K).comp (mulBy K (c1 K))] n

theorem dual_frame (z : A2 K) : ∑ i, coeff K i z • elt K i = z := by
  rw [Fin.sum_univ_three]
  change incl K (project K z) * 1 + incl K (project K (gen K (0, (1, 1)) * z)) * a1 K +
    incl K (project K (gen K (0, (1, 0)) * z)) * b1 K = z
  rw [project_gen, project_gen]
  have hbc : b1 K * c1 K + b1 K * c1 K = 0 := twice K _
  have hd : a1 K * e1 K + b1 K * c1 K = 1 := by
    have hneg : -(b1 K * c1 K) = b1 K * c1 K := neg_eq_iff_add_eq_zero.mpr hbc
    rw [← hneg, ← sub_eq_add_neg]
    exact det1 K
  change (z - odd K z) * 1 + e1 K * odd K z * a1 K + c1 K * odd K z * b1 K = z
  have h : (z - odd K z) * 1 + e1 K * odd K z * a1 K + c1 K * odd K z * b1 K =
      z - odd K z + (a1 K * e1 K + b1 K * c1 K) * odd K z := by ring
  rw [h, hd]
  ring

def combine : (Fin 3 → Coord K) →ₗ[Coord K] A2 K where
  toFun z := ∑ i, z i • elt K i
  map_add' z w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r z := by simp only [Pi.smul_apply, smul_assoc, RingHom.id_apply, Finset.smul_sum]

theorem combine_split : (combine K).comp (LinearMap.pi (coeff K)) = LinearMap.id :=
  LinearMap.ext (dual_frame K)

theorem finite : Module.Finite (Coord K) (A2 K) :=
  Module.Finite.of_surjective (combine K) fun z => ⟨fun i => coeff K i z, dual_frame K z⟩

theorem projective : Module.Projective (Coord K) (A2 K) :=
  Module.Projective.of_split _ _ (combine_split K)

omit [CharP K 2] in
private theorem presented_of_finiteType {R S : Type} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    [Algebra.FiniteType K R] [Algebra.FiniteType K S] :
    Algebra.FinitePresentation R S := by
  let := Algebra.FiniteType.isNoetherianRing K R
  exact Algebra.FinitePresentation.of_finiteType.mp
    (Algebra.FiniteType.of_restrictScalars_finiteType K R S)

omit [CharP K 2] in
theorem presented : Algebra.FinitePresentation (Coord K) (A2 K) := by
  let := finite_type K
  let := finite_type_S2 K
  exact presented_of_finiteType K (R := Coord K) (S := A2 K)

/-- Tensoring by `A2 K` over `Coord K` preserves and reflects monomorphisms
of arbitrary modules (faithful flatness). -/
theorem faithfully_flat : PGL2.FaithfulTensor (Coord K) (A2 K) :=
  fun f => PGL2.Frame.faithful (elt K) (coeff K) (dual_frame K) (project_one K) f

end
end CharTwo.Coupled
