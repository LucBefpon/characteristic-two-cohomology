import CharTwo.LocalFiltration

/-!
# Changing coordinates on a differential algebra

A multiplicative cochain isomorphism preserves the cohomology algebra
and carries the ideals of classes represented to a given order to the
corresponding ideals at the image point.
-/
namespace CharTwo.Local
noncomputable section

variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {D : Differential K A} {E : Differential K B}

/-- An algebra isomorphism commuting with the two derivations. -/
structure ChainEquiv (D : Differential K A) (E : Differential K B) where
  e : A ≃ₐ[K] B
  chain : ∀ x, E.d (e x) = e (D.d x)

namespace ChainEquiv
variable (u : ChainEquiv D E)

def symm : ChainEquiv E D where
  e := u.e.symm
  chain y := u.e.injective (by rw [AlgEquiv.apply_symm_apply, ← u.chain, AlgEquiv.apply_symm_apply])

def mapCycles := D.mapCycles E u.e.toAlgHom u.chain

def map := D.map E u.e.toAlgHom u.chain

theorem map_cls (z : D.cycles) : u.map (D.cls z) = E.cls (u.mapCycles z) := rfl

theorem mapCycles_val (z : D.cycles) : (u.mapCycles z).val = u.e z.val := rfl

theorem map_symm : u.map.comp u.symm.map = AlgHom.id K E.H := by
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := E.cls_surjective x
  rw [AlgHom.comp_apply, map_cls, map_cls, AlgHom.id_apply]
  exact congrArg E.cls (Subtype.ext (u.e.apply_symm_apply y.val))

theorem symm_map : u.symm.map.comp u.map = AlgHom.id K D.H := by
  apply AlgHom.ext
  intro x
  obtain ⟨y, rfl⟩ := D.cls_surjective x
  rw [AlgHom.comp_apply, map_cls, map_cls, AlgHom.id_apply]
  exact congrArg D.cls (Subtype.ext (u.e.symm_apply_apply y.val))

def cohomology : D.H ≃ₐ[K] E.H :=
  AlgEquiv.ofAlgHom u.map u.symm.map u.map_symm u.symm_map

theorem cohomology_cls (z : D.cycles) : u.cohomology (D.cls z) = E.cls (u.mapCycles z) := rfl

theorem order_iff (m : Ideal A) (n : Ideal B) (h : ∀ x, x ∈ m ↔ u.e x ∈ n)
    (k : ℕ) (x : A) : x ∈ m ^ k ↔ u.e x ∈ n ^ k := by
  have he : m.map u.e.toRingEquiv = n := by
    ext y
    obtain ⟨x, rfl⟩ := u.e.surjective y
    rw [Ideal.mem_map_of_equiv]
    simpa using h x
  rw [← he, ← Ideal.map_pow, Ideal.mem_map_of_equiv]
  simp

theorem class_order_iff (m : Ideal A) (n : Ideal B) (h : ∀ x, x ∈ m ↔ u.e x ∈ n)
    (k : ℕ) (x : D.H) : x ∈ L D m k ↔ u.cohomology x ∈ L E n k := by
  constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := (mem_L D m).mp hx
    exact (mem_L E n).mpr ⟨u.mapCycles z, (u.order_iff m n h k z.val).mp hz, rfl⟩
  · intro hx
    obtain ⟨z, hz, he⟩ := (mem_L E n).mp hx
    refine (mem_L D m).mpr ⟨u.symm.mapCycles z, ?_, ?_⟩
    · exact (u.order_iff m n h k _).mpr ((u.e.apply_symm_apply z.val).symm ▸ hz)
    · exact (congrArg u.cohomology.symm he).trans (u.cohomology.symm_apply_apply x)

end ChainEquiv

variable (e : A ≃ₐ[K] B) (p : Ideal A) [p.IsPrime] (q : Ideal B) [q.IsPrime]

theorem compl_eq (h : ∀ x, x ∈ p ↔ e x ∈ q) : p.primeCompl.map e = q.primeCompl := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact (h x).not.mp hx
  · intro hy
    obtain ⟨x, rfl⟩ := e.surjective y
    exact ⟨x, (h x).not.mpr hy, rfl⟩

/-- The induced equivalence of Mathlib localizations. -/
def localEquiv (h : ∀ x, x ∈ p ↔ e x ∈ q) :
    Localization.AtPrime p ≃ₐ[K] Localization.AtPrime q :=
  IsLocalization.algEquivOfAlgEquiv _ _ e (compl_eq e p q h)

theorem localEquiv_apply (h : ∀ x, x ∈ p ↔ e x ∈ q) (x : A) :
    localEquiv e p q h (algebraMap A (Localization.AtPrime p) x) =
      algebraMap B (Localization.AtPrime q) (e x) := by
  rw [localEquiv, IsLocalization.algEquivOfAlgEquiv_apply]
  exact IsLocalization.map_eq (M:=p.primeCompl) (T:=q.primeCompl) (Q:=Localization.AtPrime q) (S:=Localization.AtPrime p) _ _

end
end CharTwo.Local
