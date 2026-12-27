import PhaseTwo.LineFamily

/-!
# Uniqueness without testing polynomials on a finite field

Require equivariance and a morphism with prescribed derivative on each
line. Naturality allows testing this condition after adjoining an
algebraic closure, where the geometric uniqueness theorem applies.
-/
namespace PhaseTwo.LineFamily
noncomputable section
open CharTwo CharTwo.AffineGroup
open CharTwo.AstraSprint CharTwo.AstraSprint.Lines CharTwo.Extension.Integration
open SquarePair LineField
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 940000
variable {K A : Type} [Field K] [CharP K 2] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {G : AffineGroup K A} (red : G.Reductive)

def Integrates (e : Family G) : Prop :=
  ∀ (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2],
    Rep.IntegrationEquivariant (values red L e) ∧
    ∀ x : Null (G.extendField L), ∃ φ : (additiveLine L).Hom (G.extendField L),
      φ.tangent (unit L) = x.val ∧
      ∀ t : L, φ.point (linePoint L t) = (values red L e (scale x t)).val

theorem canonical_integrates : Integrates red (canonical red) := by
  intro L _ _ _ _
  rw [canonical_values]
  refine ⟨exp_equivariant _,?_⟩
  intro x
  obtain ⟨φ,h,_⟩ := integrates (red.extendField L) x
  exact ⟨φ,h.2⟩

theorem geometric_unique (e : Family G) (h : Integrates red e)
    (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2] [IsAlgClosed L] :
    e L = canonical red L := by
  apply values_injective red L
  rw [canonical_values]
  have hi : Rep.IntegratesGroups (values red L e) := by
    intro x
    obtain ⟨φ,hd,hφ⟩ := (h L).2 x
    rw [unit_infinite] at hd
    exact ⟨φ,hd,hφ⟩
  have he := (Rep.integration_characterization (red.extendField L) _).mp ⟨(h L).1,hi⟩
  exact he.trans (funext fun x => (exp_closed (red.extendField L) x).symm)

theorem unique (e : Family G) (hn : Natural e) (he : Integrates red e) :
    e = canonical red := by
  funext L _ _ _ _ x
  let M := AlgebraicClosure L
  let := Algebra.compHom M (algebraMap K L)
  let := IsScalarTower.of_compHom K L M
  let u := IsScalarTower.toAlgHom K L M
  have h : u.comp (e L x) = u.comp (canonical red L x) := by
    rw [← hn L M u x,← canonical_natural red L M u x,geometric_unique red e he M]
  exact AlgHom.ext fun a => u.injective (DFunLike.congr_fun h a)

theorem exists_unique : ∃! e : Family G, Natural e ∧ Integrates red e :=
  ⟨canonical red,⟨canonical_natural red,canonical_integrates red⟩,
    fun e h => unique red e h.1 h.2⟩

theorem bijective {e : Family G} (hn : Natural e) (he : Integrates red e)
    (L : Type) [Field L] [Algebra K L] [CharP L 2] [PerfectRing L 2] :
    Function.Bijective (e L) := by
  rw [unique red e hn he]
  exact (points red L).bijective

end
end PhaseTwo.LineFamily
