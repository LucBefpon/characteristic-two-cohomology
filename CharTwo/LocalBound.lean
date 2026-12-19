import CharTwo.LocalPresentation

/-!
# The local bound and domain criterion in centered coordinates

The dimension of the local cohomology ring at the origin is bounded
above by that of the second page. If the second page is a domain of
finite dimension and the dimensions agree, the point localization is
a domain and the full associated graded is the second page.
-/

namespace CharTwo.Local.Split
noncomputable section
open MvPolynomial Symbol Frontier.Lift

variable {ι K : Type} [Field K] (P : Split ι K)

theorem zero_at_origin (x : Q ι K) : aeval (0 : ι → K) (P.D.d x) = 0 := by
  have hx : x - C (constantCoeff x) ∈ origin ι K ^ 1 := by
    rw [pow_one, origin, RingHom.mem_ker, map_sub, constantCoeff_C, sub_self]
  have he := P.stable hx
  rw [map_sub, C_eq_algebraMap, Derivation.map_algebraMap, sub_zero, pow_one, origin,
    RingHom.mem_ker] at he
  rw [aeval_zero, he, map_zero]

/-- Evaluation at the origin of the cochain chart. -/
def point : P.D.H →ₐ[K] K := P.D.descend (aeval 0) P.zero_at_origin

def pointIdeal : Ideal P.D.H := RingHom.ker P.point

instance point_maximal : P.pointIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective P.point
    (fun c => ⟨algebraMap K P.D.H c, (P.point.commutes c).trans (Algebra.algebraMap_self_apply c)⟩)

instance point_prime : P.pointIdeal.IsPrime := RingHom.ker_isPrime P.point

theorem pointIdeal_eq : P.pointIdeal = P.classFiltration 1 := by
  ext a
  rw [pointIdeal, RingHom.mem_ker, classFiltration, mem_L, pow_one]
  constructor
  · intro h
    obtain ⟨z, rfl⟩ := P.D.cls_surjective a
    rw [point, Differential.descend_cls, aeval_zero, Algebra.algebraMap_self_apply] at h
    exact ⟨z, RingHom.mem_ker.mpr h, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    rw [point, Differential.descend_cls, aeval_zero, Algebra.algebraMap_self_apply]
    exact RingHom.mem_ker.mp hz

/-- Actual localization of the cohomology ring at the zero under study. -/
abbrev AtPoint := Localization.AtPrime (R := P.D.H) P.pointIdeal

/-- The local filtration obtained by extending the representative ideals. -/
abbrev localFiltration := loc (R := P.D.H) P.classFiltration P.pointIdeal

abbrev gradedLoc {R : Type} [CommRing R] (W : ℕ → Ideal R) [Filtration W]
    (p : Ideal R) [p.IsPrime] := Gr (loc W p)

abbrev LocalGr := gradedLoc (R := P.D.H) P.classFiltration P.pointIdeal

def grLocalization : P.ClassGr ≃+* P.LocalGr :=
  locGrEquiv (R := P.D.H) P.classFiltration P.pointIdeal P.pointIdeal_eq P.point_maximal

variable [CharP K 2] [Finite ι]

theorem dim_le_graded : ringKrullDim P.AtPoint ≤ ringKrullDim P.ClassGr :=
  dim_point_le_graded P.D (origin ι K) P.pointIdeal P.pointIdeal_eq.ge

/-- The square correspondence supplies a map in the direction from
the second page to the actual associated graded. -/
theorem square_map :
    ∃ f : P.E₂ →+* P.ClassGr, ∀ r, f (P.π r) = P.ν r ^ 2 := by
  let power : P.E₂ →+* P.E₂ := {
    toFun x := x ^ 2
    map_zero' := zero_pow (by decide)
    map_one' := one_pow 2
    map_add' x y := by
      rw [pow_two (x+y), add_mul, mul_add, mul_add, mul_comm y x,
        add_assoc, ← add_assoc (x*y), twice K, zero_add, pow_two, pow_two]
    map_mul' x y := mul_pow x y 2 }
  obtain ⟨f, hf⟩ := Frontier.Lift.descend P.π P.ν power P.ker_le P.π_squares
  refine ⟨f, fun r => ?_⟩
  rw [← map_pow]
  exact hf _ _ (map_pow P.π r 2)

theorem dim_graded_le : ringKrullDim P.ClassGr ≤ ringKrullDim P.E₂ := by
  obtain ⟨f, hf⟩ := P.square_map
  apply Order.krullDim_le_of_strictMono (Frontier.Lift.pull f)
  apply Frontier.Lift.strict_pull
  intro x
  obtain ⟨r, rfl⟩ := P.ν_surjective x
  exact ⟨P.π r, 2, by decide, hf r⟩

/-- Local bound before identifying the second page using split
coordinates on the tangent space. -/
theorem local_bound : ringKrullDim P.AtPoint ≤ ringKrullDim P.E₂ :=
  P.dim_le_graded.trans P.dim_graded_le

variable [IsDomain P.E₂]

/-- All second-page cycles lift in the equality case. The ring
isomorphism is determined by the two maps from graded cycles. -/
theorem recover (d : ℕ) (h₂ : ringKrullDim P.E₂ < ↑(d+1))
    (hpt : ↑d ≤ ringKrullDim P.AtPoint) :
    (∀ n x, P.orders.Cycle n x ↔ P.orders.Actual n x) ∧
    (∀ n x, P.orders.Hit n x ↔ x ∈ P.orders.H n ∧ P.orders.Early n x) ∧
    (∃ e : P.ClassGr ≃+* P.E₂, ∀ r, e (P.ν r) = P.π r) ∧ IsDomain P.ClassGr := by
  let : CharP P.E₂ 2 := charP_of_injective_ringHom (algebraMap K P.E₂).injective _
  exact Frontier.Lift.recovery _ _ _ _ P.presentation d P.compatible h₂ (hpt.trans P.dim_le_graded)

/-- The local ring itself is a domain. -/
theorem local_domain (d : ℕ) (h₂ : ringKrullDim P.E₂ < ↑(d+1))
    (hpt : ↑d ≤ ringKrullDim P.AtPoint) : IsDomain P.AtPoint := by
  let := (P.recover d h₂ hpt).2.2.2
  exact point_domain P.D _ P.pointIdeal P.pointIdeal_eq P.point_maximal

end
end CharTwo.Local.Split
