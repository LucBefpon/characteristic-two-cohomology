import CharTwo.SymbolPGLCover
import CharTwo.DescentReductive

/-!
# The adjoint form is reductive over every characteristic-two field

Over algebraically closed fields the quotient is bijective on points.
The inclusion of the coordinate algebra remains injective over field
extensions, which separately verifies geometric reducedness.
-/
namespace CharTwo.PGL2
noncomputable section
set_option autoImplicit false
open AffineGroup
open scoped TensorProduct
variable (K : Type) [Field K] [CharP K 2]
variable (L : Type) [Field L] [Algebra K L]

theorem geometric_domain : IsDomain (L ⊗[K] B K) := by
  let := SL2.finite_type K
  let := Algebra.FiniteType.baseChange (R := K) (A := A K) L
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let := ((SL2.reductive K).extendField L).domain
  exact Function.Injective.isDomain (Algebra.TensorProduct.map (AlgHom.id K L) (incl K))
    (tensor_injective (fun _ _ e => e) (incl_injective K))

variable [IsAlgClosed L]

theorem point_surjective : Function.Surjective ((projection K).point (R := L)) := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  intro z
  choose r hr using fun i => IsAlgClosed.exists_pow_nat_eq (z.eval (q K i i)) (by decide : 0 < 2)
  have hq (i j : I) : r i * r j = z.eval (q K i j) := by
    have he : (r i * r j)^2 = z.eval (q K i j)^2 := by
      rw [mul_pow,hr,hr,←map_mul,exchange,pow_two,map_mul]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h | h
    · exact h
    rwa [CharTwo.neg_eq] at h
  have hd : r ia * r ie - r ib * r ic = 1 := by
    rw [hq,hq,←map_sub,show q K ia ie - q K ib ic = 1 from det K,map_one]
  let y := SL2.matrix (r ia) (r ib) (r ic) (r ie) hd
  let w : (S K).Point L := ⟨SL2.evaluate K y⟩
  have hw (i : I) : w.eval (x K i) = r i := by
    obtain ⟨i,j⟩ := i
    change SL2.evaluate K y (SL2.entry K i j) = _
    rw [SL2.eval_entry]
    fin_cases i <;> fin_cases j <;> rfl
  refine ⟨w,Point.ext (hom_ext K fun i j => ?_)⟩
  rw [point_q,hw,hw,hq]

theorem point_bijective : Function.Bijective ((projection K).point (R := L)) :=
  ⟨point_injective K,point_surjective K L⟩

def matrices : (group K).Point L ≃* SL2.Mat L :=
  (MulEquiv.ofBijective _ (point_bijective K L)).symm.trans (SL2.points K L)

theorem trivial (U : Subgroup ((group K).Point L)) (hn : U.Normal)
    (hu : (group K).Unipotent U) : U = ⊥ := by
  let := CharP.of_ringHom_of_ne_zero (algebraMap K L) 2 (by decide)
  let f := matrices K L
  have he : U.map f.toMonoidHom = ⊥ := by
    apply SL2.trivial_radical _ (hn.map _ f.surjective)
    rintro _ ⟨u,hm,rfl⟩
    obtain ⟨n,h⟩ := hu u hm
    exact ⟨n,by rw [←map_pow,h,map_one]⟩
  exact Subgroup.map_injective (f := f.toMonoidHom) f.injective (he.trans (Subgroup.map_bot _).symm)

theorem connected : (group K).Connected (Set.univ : Set ((group K).Point L)) := by
  let f := (projection K).point (R := L)
  have pull {Z : Set ((group K).Point L)} (h : (group K).Closed Z) :
      (S K).Closed (f ⁻¹' Z) := by
    intro g hg
    obtain ⟨u,⟨n,a,c,e⟩,hn,he⟩ := h _ hg
    exact ⟨fun x => u (f x),⟨n,fun i => incl K (a i),c,fun x => e (f x)⟩,hn,fun _ hy => he _ hy⟩
  refine ⟨Set.univ_nonempty,fun U V hu hv h1 h2 => ?_⟩
  have h := ((SL2.reductive K).connected L).2 _ _ (pull hu) (pull hv)
  have include_set (Z : Set ((group K).Point L)) (he : Set.univ ⊆ f ⁻¹' Z) : Set.univ ⊆ Z := by
    intro z _
    obtain ⟨w,rfl⟩ := point_surjective K L z
    exact he (Set.mem_univ w)
  refine (h (fun x _ => h1 (Set.mem_univ (f x))) ?_).imp (include_set U) (include_set V)
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨⟨_,hx⟩,hy⟩
  have hm : f x ∈ (Set.univ ∩ U) ∩ V := ⟨⟨Set.mem_univ _,hx⟩,hy⟩
  exact Set.notMem_empty _ (h2 ▸ hm)

theorem reductive : (group K).Reductive := by
  let := finite_type K
  let L := AlgebraicClosure K
  let := geometric_domain K L
  apply ((group K).reductive_iff_one_closure L).mpr
  exact ⟨inferInstance,connected K L,fun U hn _ _ hu =>
    trivial K L U hn ((unipotent_iff_matrix _).mpr hu)⟩

theorem domain : IsDomain (B K) := by
  let := finite_type K
  exact (reductive K).domain

theorem noncommutative : ∃ x y : (group K).Point K, x*y ≠ y*x := by
  obtain ⟨x,y,h⟩ := SL2.noncommutative K
  refine ⟨(projection K).point x,(projection K).point y,fun e => h (point_injective K ?_)⟩
  rw [map_mul,map_mul,e]

end
end CharTwo.PGL2
