import PhaseTwo.ConeBasic

/-!
# Change of marked scheme tangent cones through pointed étale maps
-/
namespace PhaseTwo.Cone
noncomputable section
open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R]
    [CommRing B] [Algebra K B] [CommRing C] [Algebra K C]
    {m : Ideal R} {n : Ideal B} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {f : R →ₐ[K] B}

def Compares (K : Type) [Field K] [Algebra K R] [Algebra K B] (m : Ideal R) (n : Ideal B) :
    Prop := ∃ u : Tangent m →ₐ[K] Tangent n, Comparison u

def Equivalent (K : Type) [Field K] [Algebra K R] [Algebra K B] (m : Ideal R) (n : Ideal B) :
    Prop := ∃ e : Tangent m ≃ₐ[K] Tangent n, Preserves e.toAlgHom

theorem Equivalent.symm (h : Equivalent K m n) : Equivalent K n m := by
  obtain ⟨e,he⟩ := h
  exact ⟨e.symm,he.symm⟩

theorem Equivalent.trans (h : Equivalent K m n) (h' : Equivalent K n p) : Equivalent K m p := by
  obtain ⟨e,he⟩ := h
  obtain ⟨g,hg⟩ := h'
  exact ⟨e.trans g,hg.comp he⟩

theorem Compares.left (h : Compares K n p) (e : Equivalent K m n) : Compares K m p := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨f,hf⟩ := e
  refine ⟨u.comp f.toAlgHom,hu.graded.comp hf,hu.surjective.comp f.surjective,hu.reduced,?_⟩
  intro a ha
  apply f.injective
  rw [map_pow,map_zero]
  exact hu.kernel (f a) ha

theorem Compares.right (h : Compares K m n) (e : Equivalent K n p) : Compares K m p := by
  obtain ⟨u,hu⟩ := h
  obtain ⟨f,hf⟩ := e
  have := hu.reduced
  refine ⟨f.toAlgHom.comp u,hf.comp hu.graded,f.surjective.comp hu.surjective,
    isReduced_of_injective f.symm f.symm.injective,?_⟩
  intro a ha
  exact hu.kernel a (f.injective (ha.trans (map_zero f).symm))

theorem equivalent_jet (h : JetAt f y) :
    Equivalent K (RingHom.ker (y.comp f)) (RingHom.ker y) := by
  refine ⟨h.gradedEquiv,?_⟩
  intro q z hz
  obtain ⟨a,ha,rfl⟩ := mem_piece.mp hz
  exact mem_piece.mpr ⟨_,_,(gradedArrow_term (y := y) (f := f) rfl ha).symm⟩

theorem equivalent_equiv (e : R ≃ₐ[K] B) (he : y.comp e.toAlgHom = x) :
    Equivalent K (RingHom.ker x) (RingHom.ker y) := by
  rw [← he]
  exact equivalent_jet (JetAt.of_equiv e y)

theorem equivalent_local (h : LocalIso x y) :
    Equivalent K (RingHom.ker x) (RingHom.ker y) := by
  obtain ⟨C,_,_,_,u,f,g,rfl,rfl,hf,hg⟩ := h
  exact (equivalent_jet hf).trans (equivalent_jet hg).symm

end
end PhaseTwo.Cone
