import CharTwo.ExampleG2SL4Cone

/-! # Example 11.5, the toral quotient of pgl₄ by psl₄

We use the restricted matrix Lie algebra gl₄/kI. Trace descends in
characteristic two and identifies the quotient by psl₄ with the toral line.
-/

namespace PhaseTwo.ManuscriptLate.PGLFour
noncomputable section
open CharTwo CharTwo.G2SL4
set_option autoImplicit false
set_option maxHeartbeats 700000

variable (K : Type) [Field K]

abbrev gl := (⊤ : Submodule K (Matrix (Fin 4) (Fin 4) K))

def identity : gl K := ⟨1,Submodule.mem_top⟩

abbrev line := Submodule.span K {identity K}

abbrev pgl := gl K ⧸ line K

private def incl : SL4.sl4 K →ₗ[K] gl K := Submodule.inclusion le_top

variable [CharP K 2]

def glLie : RestrictedLie K (gl K) :=
  RestrictedLie.ofSubmodule _ (fun _ _ => Submodule.mem_top)

private theorem central (x : gl K) : (glLie K).bracket (identity K) x = 0 := by
  apply Subtype.ext
  change (1 : Matrix (Fin 4) (Fin 4) K)*x.val + x.val*1 = 0
  rw [one_mul,mul_one,CharTwo.twice K]

private theorem toral : (glLie K).rsq (identity K) = identity K :=
  Subtype.ext (one_mul (1 : Matrix (Fin 4) (Fin 4) K))

def lie : RestrictedLie K (pgl K) :=
  (glLie K).quotientCentralToral (identity K) (central K) (toral K)

def proj : RestrictedLie.Hom (glLie K) (lie K) :=
  (glLie K).quotientCentralToralHom (identity K) (central K) (toral K)

private theorem proj_surjective : Function.Surjective (proj K) :=
  Submodule.Quotient.mk_surjective (line K)

private def inclLinear : psl4 K →ₗ[K] pgl K :=
  (centerSpan K).liftQ ((proj K).toLinearMap.comp (incl K)) (by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.mem_ker,map_smul]
    have h : ((proj K).toLinearMap.comp (incl K)) (I4 K) = 0 :=
      (Submodule.Quotient.mk_eq_zero (line K)).mpr (Submodule.mem_span_singleton_self _)
    rw [h,smul_zero])

private theorem inclLinear_mk (x : SL4.sl4 K) :
    inclLinear K (projPsl4 K x) = proj K (incl K x) := rfl

/-- The inclusion psl₄ → pgl₄ induced by the traceless matrices. -/
def embed : RestrictedLie.Hom (psl4RLie K) (lie K) where
  toLinearMap := inclLinear K
  map_bracket' := by
    intro x y
    obtain ⟨a,rfl⟩ := projPsl4_surjective K x
    obtain ⟨b,rfl⟩ := projPsl4_surjective K y
    rw [← (projPsl4 K).map_bracket,inclLinear_mk,inclLinear_mk,inclLinear_mk,
      ← (proj K).map_bracket]
    rfl
  map_rsq' := by
    intro x
    obtain ⟨a,rfl⟩ := projPsl4_surjective K x
    rw [← (projPsl4 K).map_rsq,inclLinear_mk,inclLinear_mk,← (proj K).map_rsq]
    rfl

theorem embed_injective : Function.Injective (embed K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a,rfl⟩ := projPsl4_surjective K x
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    ((Submodule.Quotient.mk_eq_zero (line K)).mp (show proj K (incl K a) = 0 from hx))
  apply (Submodule.Quotient.mk_eq_zero (centerSpan K)).mpr
  exact Submodule.mem_span_singleton.mpr ⟨c,Subtype.ext (congrArg (fun y : gl K => y.val) hc)⟩

def tr : pgl K →ₗ[K] K :=
  (line K).liftQ ((Matrix.traceLinearMap (Fin 4) K K).comp (gl K).subtype) (by
    intro x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [LinearMap.mem_ker,map_smul]
    change c • (1 : Matrix (Fin 4) (Fin 4) K).trace = 0
    rw [show (1 : Matrix (Fin 4) (Fin 4) K).trace = 0 from SL4.tr_one,smul_zero])

theorem tr_proj (a : gl K) : tr K (proj K a) = a.val.trace := rfl

theorem tr_surjective : Function.Surjective (tr K) := by
  intro c
  refine ⟨proj K ⟨Matrix.single 0 0 c,Submodule.mem_top⟩,?_⟩
  rw [tr_proj]
  simp [Matrix.trace]

theorem tr_rsq (x : pgl K) : tr K ((lie K).rsq x) = (tr K x)^2 := by
  obtain ⟨a,rfl⟩ := proj_surjective K x
  rw [← (proj K).map_rsq,tr_proj,tr_proj]
  exact matrix_trace_mul_self a.val

theorem tr_bracket (x y : pgl K) : tr K ((lie K).bracket x y) = 0 := by
  have h := tr_rsq K (x+y)
  rw [(lie K).rsq_add,map_add,map_add,tr_rsq,tr_rsq,map_add,AffineGroup.add_sq K] at h
  exact add_left_cancel (h.trans (add_zero _).symm)

theorem range_embed : LinearMap.range (embed K).toLinearMap = LinearMap.ker (tr K) := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    obtain ⟨a,rfl⟩ := projPsl4_surjective K x
    change tr K (proj K (incl K a)) = 0
    exact (SL4.mem_sl4 K _).mp a.property
  intro x hx
  obtain ⟨a,rfl⟩ := proj_surjective K x
  exact ⟨projPsl4 K ⟨a.val,(SL4.mem_sl4 K _).mpr hx⟩,rfl⟩

theorem square_zero (x : pgl K) (hx : (lie K).rsq x = 0) :
    ∃ y, (psl4RLie K).rsq y = 0 ∧ embed K y = x := by
  have ht : tr K x = 0 := by
    apply IsNilpotent.eq_zero
    exact ⟨2,by rw [← tr_rsq,hx,map_zero]⟩
  have hm : x ∈ LinearMap.range (embed K).toLinearMap := by
    rw [range_embed,LinearMap.mem_ker,ht]
  obtain ⟨y,hy⟩ := hm
  refine ⟨y,embed_injective K ?_,hy⟩
  rw [(embed K).map_rsq,show embed K y = x from hy,hx,map_zero]

end
end PhaseTwo.ManuscriptLate.PGLFour
