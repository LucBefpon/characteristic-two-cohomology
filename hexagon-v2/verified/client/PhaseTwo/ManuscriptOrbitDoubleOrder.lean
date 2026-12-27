import PhaseTwo.ManuscriptOrbitDoubleDegree

/-!
# The intrinsic order filtration under the restricted splitting

The Rees algebra before untwisting uses the filtration induced by the
powers of the maximal ideal of the identity on the full orbit closure.
After inverse Frobenius twist the Laurent coefficients change scalars,
and the parameter remains fixed.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Double

open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Vertex CharTwo.Vertex.FRegular CharTwo.FamilyFields
open CharTwo.Extension.TangentAndRees CharTwo.Extension.ConstantRees
open CharTwo.Extension.FaceData CharTwo.Extension.FaceCartan CharTwo.Extension.OrbitGeometry
open CharTwo.AstraSprint.Orbit CharTwo.AstraSprint.Lines
open _root_.PhaseTwo.Orbit _root_.PhaseTwo.Clauses
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000

variable {K L R S : Type} [Field K] [Field L] [Algebra K L] [CommRing R] [Algebra K R]
    [CommRing S] [Algebra K S]

variable [CharP K 2]

def twistEquiv (e : R ≃ₐ[K] S) : Untwist K R ≃ₐ[K] Untwist K S where
  __ := ((Untwist.of K R).symm.trans e.toRingEquiv).trans (Untwist.of K S)
  commutes' c := congrArg (Untwist.of K _) (e.commutes (c^2))

variable {W : ℕ → Ideal S} [Symbol.Filtration W]
    {V : ℕ → Ideal (Untwist K S)} [Symbol.Filtration V]

def untwistRees (h : ∀ i (x : Untwist K S), x ∈ V i ↔ x.val ∈ W i) :
    Family.Rees K V ≃ₐ[K] Untwist K (Family.Rees K W) where
  toFun p := Untwist.of K _ ⟨p.val,fun i => (h _ _).mp (p.property i)⟩
  invFun p := ⟨p.val.val,fun i => (h _ _).mpr (p.val.property i)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

theorem untwist_coeff (h : ∀ i (x : Untwist K S), x ∈ V i ↔ x.val ∈ W i)
    (p : Family.Rees K V) (m : ℤ) :
    (untwistRees h p).val.val.coeff m = (p.val.coeff m).val := rfl

theorem untwist_t (h : ∀ i (x : Untwist K S), x ∈ V i ↔ x.val ∈ W i) :
    untwistRees h (Family.t K V) = Untwist.of K _ (Family.t K W) := rfl

variable {A : Type} [CommRing A] [Algebra K A] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {J : Finset F.P} {red : G.Reductive} {x : Null G}

open _root_.PhaseTwo.Rep

open CharTwo.ExtensionA204.FaceAndDoubleRees CharTwo.Extension.IntrinsicOrder

variable {e : lieRing red x ≃ₐ[K] groupRing red x}

theorem order_apply (he : RestrictedSplitting red x e) (q : ℕ) (a : lieRing red x) :
    e a ∈ orderAtOne red x q ↔ a ∈ (ordinary red x).tail q := by
  obtain ⟨v,rfl⟩ := fromExt_surj red x a
  have hs : e (fromExt red x v) ∈ orderAtOne red x q ↔
      paired red x (onLie red x v) ∈ subFilt (nZ (groupIdeal red x)) (GroupImage red x) q := by
    rw [he.ext_square,paired_onLie]
    rfl
  rw [hs,Orbit.sub_induced,(Orbit.grading red x).apply_mem_inducedFilt_iff,
    NatGrading.mem_tail_iff,NatGrading.mem_tail_iff]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro _
  rw [grading_proj,raw_proj,onLie_zero,← fromExt_val]
  exact ⟨fun h => Subtype.ext h,fun h => congrArg Subtype.val h⟩

theorem original (he : RestrictedSplitting red x e) :
    (ordinary red x).inducedFilt e = orderAtOne red x := by
  funext q
  ext b
  obtain ⟨a,rfl⟩ := e.surjective b
  rw [NatGrading.apply_mem_inducedFilt_iff,order_apply he]

theorem inverse_order (he : RestrictedSplitting red x e) (q : ℕ)
    (b : Untwist K (groupRing red x)) :
    b ∈ (internal red x).inducedFilt (twistEquiv e) q ↔ b.val ∈ orderAtOne red x q := by
  rw [← original he]
  rfl

end PhaseTwo.ManuscriptOrbit.Double
