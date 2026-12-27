import CharTwo.VertexSchemeTorus

/-!
# The torus functor on arbitrary algebras

The group-law preserving coordinate bijections are natural and
recover the original chart on K. The evaluation formula uses integral
powers of units, including negative powers.
-/
namespace CharTwo.AffineGroup.Torus
open CharTwo.Lattice
noncomputable section
set_option autoImplicit false
variable {K A S R : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing S] [Algebra K S] [CommRing R] [Algebra K R]
    {G : AffineGroup K A} {r : ℕ} (T : G.Torus r)

def chartIndex (i : Fin r) : Lattice r := Pi.single i 1

theorem chartIndex_sum (a : Lattice r) : ∑ i, a i • chartIndex i = a := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [chartIndex]
  · intro i _ h
    simp [chartIndex,Ne.symm h]
  · simp

theorem chartIndex_eval (t : Fin r → Sˣ) (i : Fin r) : ∏ j, t j ^ chartIndex i j = t i := by
  rw [Finset.prod_eq_single i]
  · simp [chartIndex]
  · intro j _ h
    simp [chartIndex,h]
  · simp

def chartOn (S : Type) [CommRing S] [Algebra K S] :
    (Hull.scheme T.τ.range).Point S →* (Fin r → Sˣ) where
  toFun x i := (T.characterCoord_groupLike (chartIndex i)).character S x
  map_one' := funext fun i => map_one ((T.characterCoord_groupLike (chartIndex i)).character S)
  map_mul' x y := funext fun i => map_mul ((T.characterCoord_groupLike (chartIndex i)).character S) x y

theorem chartOn_eval (x : (Hull.scheme T.τ.range).Point S) (a : Lattice r) :
    x.eval (T.characterCoord a) = ((∏ i, T.chartOn S x i ^ a i : Sˣ) : S) := by
  let m := (x.eval.toRingHom.toMonoidHom.comp T.characterHom).toHomUnits
  have h : m (Multiplicative.ofAdd a) = ∏ i, T.chartOn S x i ^ a i := by
    conv_lhs => rw [←chartIndex_sum a,ofAdd_sum,map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [ofAdd_zsmul,map_zpow]
    exact congrArg (· ^ a i) (Units.ext rfl)
  exact congrArg Units.val h

theorem chartOn_natural (x : (Hull.scheme T.τ.range).Point S) (e : S →ₐ[K] R) (i : Fin r) :
    T.chartOn R (Point.extend e x) i = Units.map e.toRingHom.toMonoidHom (T.chartOn S x i) :=
  Units.ext rfl

theorem chartOn_ground (t : TorusPoints K r) : T.chartOn K (T.chartPoint t) = t := by
  funext i
  apply Units.ext
  exact (T.chartPoint_eval t (chartIndex i)).trans (congrArg Units.val (chartIndex_eval t i))

theorem chartOn_injective : Function.Injective (T.chartOn S) := by
  intro x y e
  apply Point.ext
  apply AlgHom.ext
  intro z
  obtain ⟨z,rfl⟩ := T.laurentMap_surjective z
  induction z using AddMonoidAlgebra.induction_on with
  | of i =>
    rw [AddMonoidAlgebra.of_apply,T.laurentMap_single,one_smul,T.chartOn_eval,T.chartOn_eval,e]
  | add x y hx hy => simp only [map_add,hx,hy]
  | smul a z h => rw [map_smul,map_smul,map_smul,h]

def testMonomial (t : Fin r → Sˣ) : Multiplicative (Lattice r) →* S where
  toFun a := ((∏ i, t i ^ Multiplicative.toAdd a i : Sˣ) : S)
  map_one' := by
    change ((∏ i, t i ^ (0 : ℤ) : Sˣ) : S) = 1
    simp
  map_mul' a b := by
    change ((∏ i, t i ^ (Multiplicative.toAdd a i + Multiplicative.toAdd b i) : Sˣ) : S) = _
    simp only [zpow_add,Finset.prod_mul_distrib,Units.val_mul]

variable [Infinite K]

def pointOfUnits (t : Fin r → Sˣ) : (Hull.scheme T.τ.range).Point S :=
  ⟨(AddMonoidAlgebra.lift K S (Lattice r) (testMonomial t)).comp T.laurentEquiv.symm.toAlgHom⟩

theorem pointOfUnits_eval (t : Fin r → Sˣ) (a : Lattice r) :
    (T.pointOfUnits t).eval (T.characterCoord a) = ((∏ i, t i ^ a i : Sˣ) : S) := by
  change (AddMonoidAlgebra.lift K S (Lattice r) (testMonomial t))
    (T.laurentEquiv.symm (T.characterCoord a)) = _
  rw [←T.laurentEquiv_monomial,T.laurentEquiv.symm_apply_apply,
    AddMonoidAlgebra.lift_single,one_smul]
  rfl

theorem chartOn_surjective : Function.Surjective (T.chartOn S) := by
  intro t
  refine ⟨T.pointOfUnits t,funext fun i => Units.ext ?_⟩
  exact (T.pointOfUnits_eval t (chartIndex i)).trans (congrArg Units.val (chartIndex_eval t i))

def chartEquiv (S : Type) [CommRing S] [Algebra K S] :
    (Hull.scheme T.τ.range).Point S ≃* (Fin r → Sˣ) :=
  MulEquiv.ofBijective (T.chartOn S) ⟨T.chartOn_injective,T.chartOn_surjective⟩

theorem chartEquiv_ground (t : TorusPoints K r) :
    (Hull.incl T.τ.range).point ((T.chartEquiv K).symm t) = T.τ t := by
  have e : (T.chartEquiv K).symm t = T.chartPoint t := by
    apply (T.chartEquiv K).injective
    rw [MulEquiv.apply_symm_apply]
    exact (T.chartOn_ground t).symm
  rw [e]
  rfl

end
end CharTwo.AffineGroup.Torus
