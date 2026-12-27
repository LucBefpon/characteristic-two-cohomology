import SpringerAffineDual

/-!
# The rings of regular functions on Spec R

Use the canonical embeddings of the local rings of a domain into its
fraction field. The local quotient condition is proved on all opens,
including the empty open, whose ring of sections is the zero ring.
-/
noncomputable section
namespace SpringerAffine
open PrimeSpectrum TopologicalSpace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 780000
set_option synthInstance.maxHeartbeats 130000

variable {R : Type} [CommRing R] [IsDomain R] {U V W : Open R} {p : Space R}
    {x y : F R} {f : R}

def Functions (U : Open R) : Subalgebra R (U → F R) where
  carrier := {s | ∃ x ∈ Regular U, s = fun _ => x}
  add_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,(Regular U).add_mem hx hy,rfl⟩
  zero_mem' := ⟨_,(Regular U).zero_mem,rfl⟩
  mul_mem' := by
    rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
    exact ⟨_,reg_mul hx hy,rfl⟩
  one_mem' := ⟨_,regular_one U,rfl⟩
  algebraMap_mem' a := ⟨_,constant U (Submodule.mem_one.mpr ⟨a,rfl⟩),rfl⟩

theorem local_quotients (s : U → F R) :
    s ∈ Functions U ↔ ∀ p : U, ∃ (V : Open R) (_ : p.val ∈ V) (a b : R),
      ∀ q : U, q.val ∈ V → b ∉ q.val.asIdeal ∧
        s q = algebraMap R (F R) a / algebraMap R (F R) b := by
  constructor
  · rintro ⟨x,hx,rfl⟩ p
    obtain ⟨a,b,hb,e⟩ := regular_iff.mp hx p.val p.property
    exact ⟨basicOpen b,hb,a,b,fun _ hq => ⟨hq,e⟩⟩
  intro h
  by_cases hu : generic R ∈ U
  · let t : U := ⟨_,hu⟩
    have hor (p : U) : s p = s t ∧ Near 1 p.val (s t) := by
      obtain ⟨V,hv,a,b,e⟩ := h p
      have ht := (e t (generic_mem hv)).2
      obtain ⟨hb,hp⟩ := e p hv
      have hn := (map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr (nz hb)
      exact ⟨hp.trans ht.symm,b,hb,Submodule.mem_one.mpr ⟨a,by
        rw [Algebra.smul_def,mul_comm]; exact ((eq_div_iff hn).mp ht).symm⟩⟩
    exact ⟨s t,fun p hp => (hor ⟨p,hp⟩).2,funext fun p => (hor p).1⟩
  exact ⟨0,(Regular U).zero_mem,funext fun p => (hu (generic_mem p.property)).elim⟩

def cut (h : V ≤ U) : Functions U →ₐ[R] Functions V where
  toFun s := ⟨fun q => s.val ⟨q.val,h q.property⟩,by
    obtain ⟨x,hx,hs⟩ := s.property
    exact ⟨x,restrict h hx,by rw [hs]⟩⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def constMap (U : Open R) : regularRing U →ₐ[R] Functions U where
  toFun z := ⟨fun _ => z.val,z.val,z.property,rfl⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem functions_eq (z : Functions U) (p q : U) : z.val p = z.val q := by
  obtain ⟨_,_,e⟩ := z.property
  rw [e]

theorem functions_ext (p : U) {z w : Functions U} (h : z.val p = w.val p) : z = w :=
  Subtype.ext (funext fun q => (functions_eq z q p).trans (h.trans (functions_eq w p q)))

theorem functions_reg (z : Functions U) (p : U) : z.val p ∈ Regular U := by
  obtain ⟨x,hx,e⟩ := z.property
  rw [e]
  exact hx

theorem functions_empty (h : generic R ∉ U) (z w : Functions U) : z = w :=
  Subtype.ext (funext fun p => (h (generic_mem p.property)).elim)

def constEquiv (h : generic R ∈ U) : regularRing U ≃ₐ[R] Functions U :=
  AlgEquiv.ofBijective (constMap U) ⟨fun a b e =>
    Subtype.ext (congrArg (fun z : Functions U => z.val ⟨_,h⟩) e),fun z => by
      obtain ⟨x,hx,e⟩ := z.property
      exact ⟨⟨x,hx⟩,Subtype.ext e.symm⟩⟩

theorem functions_localization (f : R) : IsLocalization.Away f (Functions (basicOpen f)) := by
  by_cases hf : f = 0
  · subst f
    have he := functions_empty (U := basicOpen (0 : R)) (by rw [generic_basic]; simp)
    refine IsLocalization.Away.mk _ ?_ (fun _ => ⟨0,0,he _ _⟩) ?_
    · exact ⟨⟨_,0,he _ _,he _ _⟩,rfl⟩
    exact fun a b _ => ⟨1,by simp⟩
  let := localization hf
  exact IsLocalization.isLocalization_of_algEquiv (Submonoid.powers f) (constEquiv (generic_basic.mpr hf))

theorem clear_fraction (x : F R) : ∃ a b : R, b ≠ 0 ∧ b • x = algebraMap R (F R) a := by
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective R x
  have hn := nonZeroDivisors.ne_zero hb
  exact ⟨a,b,hn,by rw [Algebra.smul_def,mul_comm,div_mul_cancel₀ _
    ((map_ne_zero_iff _ (IsFractionRing.injective R (F R))).mpr hn)]⟩

theorem clear_function (z : Functions U) :
    ∃ a b : R, b ≠ 0 ∧ b • z = algebraMap R (Functions U) a := by
  obtain ⟨x,_,e⟩ := z.property
  obtain ⟨a,b,hb,he⟩ := clear_fraction x
  refine ⟨a,b,hb,Subtype.ext (funext fun p => ?_)⟩
  change b • z.val p = algebraMap R (F R) a
  rw [e]
  exact he

#print axioms local_quotients
#print axioms constEquiv
#print axioms functions_localization
#print axioms clear_function
end SpringerAffine
