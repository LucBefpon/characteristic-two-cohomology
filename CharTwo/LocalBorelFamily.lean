import CharTwo.LocalParameterSpace
import CharTwo.LocalOffzero
import CharTwo.LocalUnipotent
import CharTwo.CascadePath

/-!
# Polynomial family inside the Borel orbit

The additive coordinates are an ordered product of positive root
parameters. A separate nonzero coordinate scales each cascade summand.
The localization has N+r parameters, and distinct geometric images
suffice even in the presence of inseparable orbit directions.
-/

namespace CharTwo.AffineGroup
open CharTwo.Local
noncomputable section
set_option autoImplicit false

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}

namespace Flag.Data.RootGroups
variable (p : d.RootGroups)

def factors (l : List ↥d.roots) (z : ↥d.roots → K) : G.Point K :=
  (l.map fun i => (p.root i.val i.property).plus.u (z i)).prod

variable [Infinite K]

def universal (l : List ↥d.roots) (z : ↥d.roots → B) : G.Point B :=
  (l.map fun i => Point.extend (Polynomial.aeval (z i)) (p.root i.val i.property).plus.path).prod

theorem universal_at (l : List ↥d.roots) (z : ↥d.roots → B) (q : B →ₐ[K] K) :
    Point.extend q (p.universal l z) = p.factors l (fun i => q (z i)) := by
  rw [universal,map_list_prod,List.map_map,factors]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i _
  rw [Function.comp_apply,Point.extend_extend]
  have he : q.comp (Polynomial.aeval (z i)) = Arc.atScalar K (q (z i)) := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,Polynomial.aeval_X,Arc.atScalar_eval,Polynomial.eval_X]
    rfl
  rw [he]
  exact (p.root i.val i.property).plus.path_at _

omit [Infinite K] in
theorem factors_contract (hp : d.PositiveHeights) (l : List ↥d.roots) (z : ↥d.roots → K) :
    F.Contracts d.twiceRho (p.factors l z) := by
  induction l with
  | nil =>
    rw [factors,List.map_nil,List.prod_nil]
    exact F.contracts_one _
  | cons i l ih =>
    rw [factors,List.map_cons,List.prod_cons]
    exact ((p.root _ i.property).plus.contracted _ (hp _ i.property) _).mul ih

theorem factors_upper [CharP K 2] [Algebra.FiniteType K A] (hp : d.PositiveHeights)
    (l : List ↥d.roots) (z : ↥d.roots → K) : p.factors l z ∈ F.U := by
  refine ⟨Subgroup.list_prod_mem _ (fun g hg => ?_),
    (p.factors_contract hp l z).unipotent d⟩
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  exact ((p.root _ i.property).positive _).1

end Flag.Data.RootGroups

namespace Flag.Data
variable {x : G.lie} {v : F.P → G.lie} (d)

abbrev ChartRing := ParameterSpace.Ring K ↥d.roots ↥d.cascade

def weighted (v : F.P → G.lie) (c : ↥d.cascade → Kˣ) : G.lie :=
  ∑ i : d.cascade, (c i : K) • v i.val

variable {d}

theorem CascadeVector.weighted_translate [IsAlgClosed K] (h : d.CascadeVector x v)
    (c : ↥d.cascade → Kˣ) :
    ∃ t : TorusPoints K F.rank, localAd (F.T.τ t) x = d.weighted v c := by
  classical
  let f (i : F.P) := if hi : i ∈ d.cascade then c ⟨i,hi⟩ else 1
  obtain ⟨t,ht⟩ := h.translate f
  refine ⟨t,?_⟩
  rw [ht,← Finset.sum_coe_sort,weighted]
  exact Finset.sum_congr rfl fun i _ => by rw [show f i.val = c i from dite_eq_left i.property]

namespace RootGroups
variable (p : d.RootGroups) (l : List ↥d.roots) (v : F.P → G.lie)

/-- Injectivity of the ordered root product followed by the orbit
map, including the independent toral coefficients. -/
def Separate : Prop :=
  ∀ (a b : ↥d.roots → K) (s t : ↥d.cascade → Kˣ),
    localAd (p.factors l a) (d.weighted v s) = localAd (p.factors l b) (d.weighted v t) →
      a = b ∧ s = t

variable [CharP K 2] [Algebra.FiniteType K A] [Infinite K]

def chartGroup : G.Point d.ChartRing :=
  p.universal l (fun i => ParameterSpace.coord K _ _ (.inl i))

def chartVector : G.Q →ₐ[K] d.ChartRing :=
  MvPolynomial.aeval fun i => ∑ j : d.cascade,
    ParameterSpace.coord K _ _ (.inr j) *
      (p.chartGroup l).eval (localOrbit (G := G) (v j.val) (MvPolynomial.X i))

def chartAdd (q : d.ChartRing →ₐ[K] K) (i : d.roots) : K :=
  q (ParameterSpace.coord K _ _ (.inl i))

def chartUnit (q : d.ChartRing →ₐ[K] K) (i : d.cascade) : Kˣ :=
  Units.mk0 (q (ParameterSpace.coord K _ _ (.inr i))) (ParameterSpace.nonzero q i)

theorem chart_value (q : d.ChartRing →ₐ[K] K) :
    q.comp (p.chartVector l v) =
      G.model.atVector (localAd (p.factors l (chartAdd q)) (d.weighted v (chartUnit q))) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply,chartVector,MvPolynomial.aeval_X,Restricted.atVector_X,
    ← Module.Basis.coord_apply,weighted,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_smul,map_smul,Module.Basis.coord_apply,smul_eq_mul]
  change _ * (Point.extend q (p.chartGroup l)).eval _ = _
  rw [chartGroup,p.universal_at, localOrbit_eval,Restricted.atVector_X]
  rfl

theorem chart_injective (hi : p.Separate l v) : PointInjective (p.chartVector l v) := by
  intro q q' h
  change q.comp _ = q'.comp _ at h
  rw [chart_value,chart_value] at h
  have he : localAd (p.factors l (chartAdd q)) (d.weighted v (chartUnit q)) =
      localAd (p.factors l (chartAdd q')) (d.weighted v (chartUnit q')) := by
    apply G.model.basis.ext_elem
    intro i
    rw [← G.model.atVector_X,← G.model.atVector_X,h]
  obtain ⟨ha,hb⟩ := hi _ _ _ _ he
  apply ParameterSpace.ext
  rintro (i | j)
  · exact congrFun ha i
  · exact congrArg Units.val (congrFun hb j)

variable [IsAlgClosed K]

def chart (h : d.CascadeVector x v) (hp : d.PositiveHeights)
    (hr : d.cascade.card = d.r) (hi : p.Separate l v) : d.BorelChart x d.ChartRing where
  poly := p.chartVector l v
  points q := by
    obtain ⟨t,ht⟩ := h.weighted_translate (chartUnit q)
    let u := p.factors l (chartAdd q)
    refine ⟨u⁻¹,unipotents_inv (p.factors_upper hp l _),(F.T.τ t)⁻¹,
      F.T.τ.range.inv_mem ⟨t,rfl⟩,?_⟩
    rw [chart_value,← ht,← localAd_mul,localAd,mul_inv_rev]
  injective := p.chart_injective l v hi
  dimension := by
    have hl := ParameterSpace.lower K ↥d.roots ↥d.cascade
    rw [Fintype.card_coe,Fintype.card_coe,hr] at hl
    exact hl

theorem offzero [IsDomain A] {s : G.Smooth} {a : F.P} (h : d.CascadeVector x v)
    (hx : G.rsq x = 0) (ha : a ∈ d.cascade) (hn : v a ≠ 0)
    (ht : F.T.SelfCentralizing) (hc : CommutingPositions F (v a))
    (hb : F.T.RootBounds s d.D) (hp : d.PositiveHeights) (hr : d.cascade.card = d.r)
    (hi : p.Separate l v) : d.Offzero x := by
  let := ParameterSpace.domain K ↥d.roots ↥d.cascade
  let := ParameterSpace.finite K ↥d.roots ↥d.cascade
  exact Data.offzero h hx ha hn ht hc hb (p.chart l v h hp hr hi)

end RootGroups
end Flag.Data
end
end CharTwo.AffineGroup
