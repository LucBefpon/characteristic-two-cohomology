import PhaseTwo.HeightGraded

/-! # Symbols of a subspace for an increasing filtration

The component of every height is required to have a representative from
the subspace. This is compatible both with filtered maps and with scalar
extension, without assumptions of finite dimension or separatedness.
-/
namespace PhaseTwo.CohomologyHeight
noncomputable section
open CharTwo CharTwo.AffineGroup HeightField HeightGraded
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K R : Type} [Field K] [CommRing R] [Algebra K R]

def symbols (U : Increasing K R) (P : Submodule K R) : Submodule K U.Gr where
  carrier := {z | ∀ m, ∃ x : U.space m, x.val ∈ P ∧ U.term m x = U.component m z}
  zero_mem' m := ⟨0,P.zero_mem,by rw [map_zero,map_zero]⟩
  add_mem' := by
    intro z w hz hw m
    obtain ⟨x,hx,he⟩ := hz m
    obtain ⟨y,hy,hf⟩ := hw m
    exact ⟨x+y,P.add_mem hx hy,by rw [map_add,map_add,he,hf]⟩
  smul_mem' := by
    intro c z hz m
    obtain ⟨x,hx,he⟩ := hz m
    exact ⟨c • x,P.smul_mem c hx,by rw [map_smul,map_smul,he]⟩

variable {U : Increasing K R} {P : Submodule K R}

theorem mem_symbols {z : U.Gr} :
    z ∈ symbols U P ↔ ∀ m, ∃ x : U.space m, x.val ∈ P ∧ U.term m x = U.component m z :=
  Iff.rfl

theorem term_mem {m : ℤ} (x : U.space m) (hx : x.val ∈ P) : U.term m x ∈ symbols U P := by
  intro n
  by_cases hn : n = m
  · subst n
    exact ⟨x,hx,(U.component_term _ _).symm⟩
  exact ⟨0,P.zero_mem,by rw [U.component_other hn,map_zero]⟩

theorem symbols_grade (m : ℤ) (z : U.Gr) : z ∈ symbols U P ⊓ U.grade m ↔
    ∃ x : U.space m, x.val ∈ P ∧ U.term m x = z := by
  constructor
  · rintro ⟨h,⟨x,rfl⟩⟩
    simpa only [U.component_term] using h m
  rintro ⟨x,hx,rfl⟩
  exact ⟨term_mem x hx,⟨x,rfl⟩⟩

variable {S : Type} [CommRing S]

section
variable [Algebra K S] {V : Increasing K S} {Q : Submodule K S}

theorem symbols_map {f : R →ₐ[K] S} (hf : U.Preserves V f)
    (hp : ∀ x ∈ P, f x ∈ Q) {z : U.Gr} (hz : z ∈ symbols U P) :
    hf.grMap z ∈ symbols V Q := by
  intro m
  obtain ⟨x,hx,he⟩ := hz m
  exact ⟨⟨_,hf m _ x.property⟩,hp _ hx,by
    rw [← hf.grMap_term,he,hf.grMap_component]⟩

theorem symbols_equiv {e : R ≃ₐ[K] S} (hf : U.Preserves V e.toAlgHom)
    (hg : V.Preserves U e.symm.toAlgHom) (he : ∀ x, e x ∈ Q ↔ x ∈ P) (z : U.Gr) :
    Increasing.grEquiv hf hg z ∈ symbols V Q ↔ z ∈ symbols U P := by
  refine ⟨fun hz => ?_,symbols_map hf (fun x => (he x).mpr)⟩
  have hb (y : S) (hy : y ∈ Q) : e.symm y ∈ P := by
    rw [← he,e.apply_symm_apply]
    exact hy
  have ht : (Increasing.grEquiv hf hg).symm (Increasing.grEquiv hf hg z) ∈ symbols U P :=
    symbols_map hg hb hz
  rwa [AlgEquiv.symm_apply_apply] at ht

end

variable {L : Type} [Field L] [Algebra K L] [Algebra L S]
    {V : Increasing L S} {Q : Submodule L S} {e : R →+* S}

theorem symbols_base (b : Base U V e) (hp : extendSpace b.scalar P = Q) :
    extendSpace b.extends_theta (symbols U P) = symbols V Q := by
  subst Q
  apply le_antisymm
  · apply (extend_le _ _ _).mpr
    intro z hz m
    obtain ⟨x,hx,he⟩ := hz m
    exact ⟨⟨_,b.mem m x.property⟩,(mem_ground_extend _ _ _).mpr hx,by
      rw [← b.theta_term,he,b.theta_component]⟩
  intro z hz
  apply (mem_extendSpace _ _ _).mpr
  intro p m
  obtain ⟨x,hx,he⟩ := hz m
  exact ⟨⟨_,b.part_mem m p x.property⟩,(mem_extendSpace _ _ _).mp hx p,by
    rw [← b.part_term,he,b.part_component]⟩

end
end PhaseTwo.CohomologyHeight
