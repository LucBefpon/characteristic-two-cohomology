import PhaseTwo.MultiplicityLocalPair

/-!
# Homogeneous comparisons of scheme tangent cones

A comparison below exhibits the second cone as the reduction of the first.
The map on coordinate rings preserves the grading, is surjective, and
kills precisely those elements with zero square.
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

def Preserves (u : Tangent m →ₐ[K] Tangent n) : Prop :=
  ∀ ⦃q : ℕ⦄ ⦃a : Tangent m⦄, a ∈ piece K m q → u a ∈ piece K n q

variable {u : Tangent m →ₐ[K] Tangent n} {v : Tangent n →ₐ[K] Tangent p}

theorem Preserves.comp (hv : Preserves v) (hu : Preserves u) : Preserves (v.comp u) :=
  fun _ _ ha => hv (hu ha)

theorem Preserves.proj_eq (hu : Preserves u) (q : ℕ) (a : Tangent m) :
    u (proj (adic m) q a) = proj (adic n) q (u a) := by
  induction a using gr_induction _ with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,map_add]
  | hom i a ha =>
    have h : term (adic m) i a ha ∈ piece K m i := mem_piece.mpr ⟨a,ha,rfl⟩
    rw [project_of_piece h,project_of_piece (hu h)]
    split
    · rfl
    exact map_zero u

theorem Preserves.onto (hu : Preserves u) (hs : Function.Surjective u)
    {q : ℕ} {b : Tangent n} (hb : b ∈ piece K n q) :
    ∃ a ∈ piece K m q, u a = b := by
  obtain ⟨a,rfl⟩ := hs b
  exact ⟨_,project_piece q a,(hu.proj_eq q a).trans (project_eq hb)⟩

theorem Preserves.symm {e : Tangent m ≃ₐ[K] Tangent n} (he : Preserves e.toAlgHom) :
    Preserves e.symm.toAlgHom := by
  intro q a ha
  obtain ⟨b,hb,he'⟩ := he.onto e.surjective ha
  rw [← he',AlgEquiv.coe_toAlgHom,AlgEquiv.coe_toAlgHom,e.symm_apply_apply]
  exact hb

structure Comparison (u : Tangent m →ₐ[K] Tangent n) : Prop where
  graded : Preserves u
  surjective : Function.Surjective u
  reduced : IsReduced (Tangent n)
  kernel : ∀ a, u a = 0 → a ^ 2 = 0

theorem Comparison.zero (h : Comparison u) (a : Tangent m) :
    u a = 0 ↔ a ^ 2 = 0 := by
  have := h.reduced
  exact ⟨h.kernel a,fun ha => IsReduced.eq_zero _ ⟨2,by rw [← map_pow,ha,map_zero]⟩⟩

theorem Comparison.radical (h : Comparison u) :
    nilradical (Tangent m) = RingHom.ker u := by
  have := h.reduced
  ext a
  rw [mem_nilradical,RingHom.mem_ker]
  exact ⟨fun ha => IsReduced.eq_zero _ (ha.map u),fun ha => ⟨2,h.kernel _ ha⟩⟩

def Comparison.iso (h : Comparison u) : Reduced (Tangent m) ≃ₐ[K] Tangent n :=
  (Ideal.quotientEquivAlgOfEq K h.radical).trans
    (Ideal.quotientKerAlgEquivOfSurjective h.surjective)

theorem Comparison.iso_mk (h : Comparison u) (a : Tangent m) :
    h.iso (Ideal.Quotient.mk _ a) = u a :=
  Ideal.quotientKerAlgEquivOfSurjective_mk h.surjective a

theorem Comparison.homogeneous (h : Comparison u) (q : ℕ) :
    h.iso '' (Ideal.Quotient.mk (nilradical (Tangent m)) '' (piece K m q : Set (Tangent m))) =
      (piece K n q : Set (Tangent n)) := by
  ext b
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩
    rw [h.iso_mk]
    exact h.graded ha
  intro hb
  obtain ⟨a,ha,hb'⟩ := h.graded.onto h.surjective hb
  exact ⟨_,⟨a,ha,rfl⟩,(h.iso_mk _).trans hb'⟩

end
end PhaseTwo.Cone
