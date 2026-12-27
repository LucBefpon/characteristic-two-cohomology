import CharTwo.ExampleCoupledGroup
import CharTwo.SymbolPGLReductive
import CharTwo.SymbolPGLWeights

/-!
# Connected reductivity of `G = (SL₂ × SL₂) / μ₂^diag` and `PGL₂ × PGL₂`

Over algebraically closed extensions `L`, the central quotient maps
`SL₂ × SL₂ → G → PGL₂ × PGL₂` are bijective on `L`-points, while the
coordinate inclusions detect geometric domains. This proves connected
reductivity over every characteristic-two field `K` and instantiates
Theorems A and B.
-/
namespace CharTwo.Coupled
noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open AffineGroup

variable (K : Type) [Field K] [CharP K 2]
variable (L : Type) [Field L] [Algebra K L]

private theorem domain_of_reductive {A B : Type} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra K B] [Algebra.FiniteType K A]
    {G : AffineGroup K A} (hG : G.Reductive)
    (f : B →ₐ[K] A) (hf : Function.Injective f) :
    IsDomain (L ⊗[K] B) := by
  let := Algebra.FiniteType.baseChange (R := K) (A := A) L
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let := (hG.extendField L).domain
  exact Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id K L) f)
    (PGL2.tensor_injective (fun _ _ e => e) hf)

theorem geometric_domain : IsDomain (L ⊗[K] Coord K) := by
  let := finite_type_S2 K
  exact domain_of_reductive K L (reductiveS2 K) (incl K) (incl_injective K)

theorem geometric_domain_Adj : IsDomain (L ⊗[K] BAdj K) := by
  let := finite_type_S2 K
  exact domain_of_reductive K L (reductiveS2 K) ((incl K).comp (adjIncl K))
    (fun _ _ h => adjIncl_injective K (incl_injective K (by simpa only [AlgHom.comp_apply] using h)))

section AlgClosed
variable [IsAlgClosed L]

theorem point_surjective : Function.Surjective ((projection K).point (R := L)) := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  intro z
  choose r hr using fun g =>
    IsAlgClosed.exists_pow_nat_eq (z.eval (q K g g)) (by decide : 0 < 2)
  have hq (g₁ g₂ : GenIdx) : r g₁ * r g₂ = z.eval (q K g₁ g₂) := by
    have he : (r g₁ * r g₂) ^ 2 = z.eval (q K g₁ g₂) ^ 2 := by
      rw [mul_pow, hr, hr, ← map_mul, exchange, pow_two, map_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    · rwa [CharTwo.neg_eq] at h
  have hd1 : r (0, (0, 0)) * r (0, (1, 1)) - r (0, (0, 1)) * r (0, (1, 0)) = 1 := by
    rw [hq, hq, ← map_sub, det1_q, map_one]
  have hd2 : r (1, (0, 0)) * r (1, (1, 1)) - r (1, (0, 1)) * r (1, (1, 0)) = 1 := by
    rw [hq, hq, ← map_sub, det2_q, map_one]
  let y₁ := SL2.matrix (r (0, (0, 0))) (r (0, (0, 1))) (r (0, (1, 0))) (r (0, (1, 1))) hd1
  let y₂ := SL2.matrix (r (1, (0, 0))) (r (1, (0, 1))) (r (1, (1, 0))) (r (1, (1, 1))) hd2
  let w : (S2 K).Point L := ⟨evaluateS2 K y₁ y₂⟩
  have hw (g : GenIdx) : w.eval (gen K g) = r g := by
    rcases g with ⟨k, ⟨i, j⟩⟩
    fin_cases k
    · change evaluateS2 K y₁ y₂ (x1 K (i, j)) = _
      rw [evalS2_x1]
      fin_cases i <;> fin_cases j <;> rfl
    · change evaluateS2 K y₁ y₂ (x2 K (i, j)) = _
      rw [evalS2_x2]
      fin_cases i <;> fin_cases j <;> rfl
  refine ⟨w, Point.ext (hom_ext K fun g₁ g₂ => ?_)⟩
  rw [point_q, hw, hw, hq]

theorem point_bijective : Function.Bijective ((projection K).point (R := L)) :=
  ⟨point_injective K, point_surjective K L⟩

theorem adjProj_point_bijective : Function.Bijective ((adjProj K).point (R := L)) := by
  let f : (SL2.group K).Point L × (SL2.group K).Point L →
      (PGL2.group K).Point L × (PGL2.group K).Point L :=
    Prod.map ((PGL2.projection K).point (R := L)) ((PGL2.projection K).point (R := L))
  have hf : Function.Bijective f :=
    (PGL2.point_bijective K L).prodMap (PGL2.point_bijective K L)
  have heq : (adjProj K).point (R := L) =
      (prodPoints (PGL2.group K) (PGL2.group K) L).symm ∘ f ∘
        (prodPoints (SL2.group K) (SL2.group K) L) := by
    funext x
    apply (prodPoints (PGL2.group K) (PGL2.group K) L).injective
    simp only [Function.comp_apply, MulEquiv.apply_symm_apply, f]
    rfl
  rw [heq]
  exact (MulEquiv.bijective _).comp (hf.comp (MulEquiv.bijective _))

theorem toAdj_point_bijective : Function.Bijective ((toAdj K).point (R := L)) := by
  have hcomp : ((toAdj K).point (R := L)) ∘ ((projection K).point (R := L)) =
      (adjProj K).point (R := L) := by
    funext x
    change ((toAdj K).comp (projection K)).point x = _
    rw [toAdj_comp_projection]
  have hbij := adjProj_point_bijective K L
  rw [← hcomp] at hbij
  refine ⟨fun x y hxy => ?_, hbij.2.of_comp⟩
  obtain ⟨x', rfl⟩ := (point_bijective K L).2 x
  obtain ⟨y', rfl⟩ := (point_bijective K L).2 y
  exact congrArg _ (hbij.1 hxy)

private theorem connected_of_surj {B : Type} [CommRing B] [Algebra K B]
    {H : AffineGroup K B} (φ : (S2 K).Hom H)
    (hsurj : Function.Surjective (φ.point (R := L))) :
    H.Connected (Set.univ : Set (H.Point L)) := by
  let f := φ.point (R := L)
  have pull {Z : Set (H.Point L)} (h : H.Closed Z) : (S2 K).Closed (f ⁻¹' Z) := by
    intro g hg
    obtain ⟨u, ⟨n, a, c, e⟩, hn, he⟩ := h _ hg
    exact ⟨fun x => u (f x), ⟨n, fun i => φ.pull (a i), c, fun x => e (f x)⟩, hn,
      fun _ hy => he _ hy⟩
  refine ⟨Set.univ_nonempty, fun U V hu hv h1 h2 => ?_⟩
  have h := ((reductiveS2 K).connected L).2 _ _ (pull hu) (pull hv)
  have include_set (Z : Set (H.Point L)) (he : Set.univ ⊆ f ⁻¹' Z) : Set.univ ⊆ Z := by
    intro z _
    obtain ⟨w, rfl⟩ := hsurj z
    exact he (Set.mem_univ w)
  refine (h (fun x _ => h1 (Set.mem_univ (f x))) ?_).imp (include_set U) (include_set V)
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨_, hx⟩, hy⟩
  have hm : f x ∈ (Set.univ ∩ U) ∩ V := ⟨⟨Set.mem_univ _, hx⟩, hy⟩
  exact Set.notMem_empty _ (h2 ▸ hm)

omit [IsAlgClosed L] in
private theorem trivial_of_bij {B : Type} [CommRing B] [Algebra K B]
    {H : AffineGroup K B} (φ : (S2 K).Hom H)
    (hbij : Function.Bijective (φ.point (R := L)))
    (U : Subgroup (H.Point L)) (hn : U.Normal) (hu : H.Unipotent U) : U = ⊥ := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let e : H.Point L ≃* SL2.Mat L × SL2.Mat L :=
    (MulEquiv.ofBijective _ hbij).symm.trans (pointsS2 K L)
  have h1 : U.map ((MonoidHom.fst _ _).comp e.toMonoidHom) = ⊥ := by
    apply SL2.trivial_radical
    · exact hn.map _ (Prod.fst_surjective.comp e.surjective)
    · rintro _ ⟨u, hm, rfl⟩
      obtain ⟨n, h⟩ := hu u hm
      exact ⟨n, by rw [← map_pow, h, map_one]⟩
  have h2 : U.map ((MonoidHom.snd _ _).comp e.toMonoidHom) = ⊥ := by
    apply SL2.trivial_radical
    · exact hn.map _ (Prod.snd_surjective.comp e.surjective)
    · rintro _ ⟨u, hm, rfl⟩
      obtain ⟨n, h⟩ := hu u hm
      exact ⟨n, by rw [← map_pow, h, map_one]⟩
  apply (Subgroup.eq_bot_iff_forall _).mpr
  intro u huU
  have hf : (e u).1 = 1 :=
    (Subgroup.eq_bot_iff_forall _).mp h1 (e u).1 ⟨u, huU, rfl⟩
  have hs : (e u).2 = 1 :=
    (Subgroup.eq_bot_iff_forall _).mp h2 (e u).2 ⟨u, huU, rfl⟩
  exact e.injective ((Prod.ext hf hs).trans (map_one e).symm)

theorem connected : (group K).Connected (Set.univ : Set ((group K).Point L)) :=
  connected_of_surj K L (projection K) (point_surjective K L)

theorem trivial (U : Subgroup ((group K).Point L)) (hn : U.Normal)
    (hu : (group K).Unipotent U) : U = ⊥ :=
  trivial_of_bij K L (projection K) (point_bijective K L) U hn hu

end AlgClosed

theorem reductive : (group K).Reductive := by
  let := finite_type K
  let L := AlgebraicClosure K
  let := geometric_domain K L
  apply ((group K).reductive_iff_one_closure L).mpr
  exact ⟨inferInstance, connected K L, fun U hn _ _ hu =>
    trivial K L U hn ((unipotent_iff_matrix _).mpr hu)⟩

theorem reductiveAdj : (Adj K).Reductive := by
  let := finite_type_Adj K
  let L := AlgebraicClosure K
  let := geometric_domain_Adj K L
  apply ((Adj K).reductive_iff_one_closure L).mpr
  exact ⟨inferInstance,
    connected_of_surj K L (adjProj K) (adjProj_point_bijective K L).2,
    fun U hn _ _ hu =>
      trivial_of_bij K L (adjProj K) (adjProj_point_bijective K L) U hn
        ((unipotent_iff_matrix _).mpr hu)⟩

theorem domain : IsDomain (Coord K) := by
  let := finite_type K
  exact (reductive K).domain

theorem noncommutative : ∃ x y : (group K).Point K, x * y ≠ y * x := by
  obtain ⟨x, y, h⟩ := noncommutativeS2 K
  refine ⟨(projection K).point x, (projection K).point y, fun e => h (point_injective K ?_)⟩
  rw [map_mul, map_mul, e]

attribute [local instance] finite_type finite_type_Adj

theorem theoremA : (group K).EvaluationAndSymbols (reductive K).smooth :=
  (reductive K).evaluation_and_symbols

theorem theoremA_Adj : (Adj K).EvaluationAndSymbols (reductiveAdj K).smooth :=
  (reductiveAdj K).evaluation_and_symbols

theorem theoremB [IsAlgClosed K] :
    Nonempty (group K).Flag ∧ ∀ W : (group K).Flag, Nonempty W.Data ∧
      ∀ t : W.Data, t.IndexConventions (reductive K) ∧ t.WeightsAndDegrees (reductive K) ∧
        (group K).extAction_graded.ModuleShift (group K).extInternal t.D t.D := by
  obtain ⟨w, h⟩ := root_data_existence K (group K) (reductive K)
  exact ⟨w, fun W => ⟨h W, fun t => ⟨t.index_conventions _, t.weights_and_degrees _,
    t.derived_module_shift (reductive K)⟩⟩⟩

end
end CharTwo.Coupled
