import PhaseTwo.ManuscriptOrbitSmoothSquare

/-!
# Removing toral generators by derivations

Over a domain, a derivation vanishing on D and nonzero on a generator
z with square in D detects the coefficient of z. Repeating the argument
removes a family of such generators with diagonal derivatives.
-/

noncomputable section
namespace PhaseTwo.ManuscriptOrbit.Smooth

open CharTwo CharTwo.Symbol Module
open _root_.PhaseTwo.Multiplicity _root_.PhaseTwo.Cone _root_.PhaseTwo.Chart
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

variable {K R B C : Type} [Field K] [CommRing R] [Algebra K R] [CommRing B] [Algebra K B]
    [CommRing C] [Algebra K C]
    {m : Ideal R} {p : Ideal C}
    {x : R →ₐ[K] K} {y : B →ₐ[K] K} {z : C →ₐ[K] K}


open CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.OrbitRank
open CharTwo.AstraSprint.Levi CharTwo.AstraSprint.Lines CharTwo.AstraSprint.Orbit
open CharTwo.Extension.Integration CharTwo.Extension.WeylInvolutions
open CharTwo.Extension.TangentAndRees CharTwo.Extension.OrbitGeometry
open CharTwo.ExtensionA204.IntegrationDischarge CharTwo.ExtensionA204.FaceAndDoubleRees
open _root_.PhaseTwo.Rep _root_.PhaseTwo.Orbit _root_.PhaseTwo.Residual
open _root_.PhaseTwo.Interval _root_.PhaseTwo.Slice _root_.PhaseTwo.Span

variable {A : Type} [CommRing A] [Algebra K A] [CharP K 2] [IsAlgClosed K]
    [Algebra.FiniteType K A] {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {w : F.P ≃ₗ[ℤ] F.P} {n : G.Point K} {red : G.Reductive}
    {a b : Null G} {t : GroupCoord red a →ₐ[K] K} {l : Coord a.property →ₐ[K] K}
open _root_.PhaseTwo.ManuscriptOrbit.Models CharTwo.Lattice
open CharTwo.Extension.Rigidity


variable {ι : Type} [Fintype ι]

omit [CharP K 2] [IsAlgClosed K] in
theorem affine_in_generator (D : Subalgebra K R) {z : R} (hz : z^2 ∈ D)
    {T : Set R} (hT : ∀ t ∈ T, t ∈ D ∨ t = z) {a : R} (ha : a ∈ Algebra.adjoin K T) :
    ∃ b ∈ D, ∃ c ∈ D, a = b + c*z := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hT x hx with h | rfl
    · exact ⟨x,h,0,D.zero_mem,by rw [zero_mul,add_zero]⟩
    exact ⟨0,D.zero_mem,1,D.one_mem,by rw [one_mul,zero_add]⟩
  | algebraMap c => exact ⟨_,D.algebraMap_mem c,0,D.zero_mem,by rw [zero_mul,add_zero]⟩
  | add _ _ _ _ hu hv =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hu
    obtain ⟨c,hc,d,hd,rfl⟩ := hv
    exact ⟨_,D.add_mem ha hc,_,D.add_mem hb hd,by ring⟩
  | mul _ _ _ _ hu hv =>
    obtain ⟨a,ha,b,hb,rfl⟩ := hu
    obtain ⟨c,hc,d,hd,rfl⟩ := hv
    exact ⟨_,D.add_mem (D.mul_mem ha hc) (D.mul_mem (D.mul_mem hb hd) hz),
      _,D.add_mem (D.mul_mem ha hd) (D.mul_mem hb hc),by ring⟩

omit [CharP K 2] [IsAlgClosed K] in
theorem eliminate [IsDomain R] (D : Subalgebra K R) (z : ι → R) (δ : ι → Derivation K R R)
    (hz : ∀ i, (z i)^2 ∈ D) (hd : ∀ i, ∀ a ∈ D, δ i a = 0)
    (hi : ∀ i, δ i (z i) ≠ 0) (hj : ∀ i j, i ≠ j → δ i (z j) = 0)
    (hgen : ∀ C : Subalgebra K R, D ≤ C → (∀ i, z i ∈ C) → ∀ x, x ∈ C)
    {x : R} (hx : ∀ i, δ i x = 0) : x ∈ D := by
  let S (s : Finset ι) := (D : Set R) ∪ z '' (s : Set ι)
  let B (s : Finset ι) := Algebra.adjoin K (S s)
  have hb (s) : D ≤ B s := fun _ h => Algebra.subset_adjoin (.inl h)
  have h (s) : x ∈ B s → x ∈ D := by
    induction s using Finset.induction_on with
    | empty =>
      refine fun he => (show B ∅ ≤ D from Algebra.adjoin_le ?_) he
      rintro a (ha | ⟨i,hi,_⟩)
      · exact ha
      exact (Finset.notMem_empty i hi).elim
    | insert i s his ih =>
      intro he
      have ht : ∀ a ∈ S (insert i s), a ∈ B s ∨ a = z i := by
        rintro a (ha | ⟨j,hj,rfl⟩)
        · exact Or.inl (hb s ha)
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact Or.inr rfl
        exact Or.inl (Algebra.subset_adjoin (.inr ⟨_,hj,rfl⟩))
      have hu (a) (ha : a ∈ B s) : δ i a = 0 := by
        induction ha using Algebra.adjoin_induction with
        | mem a ha =>
          rcases ha with ha | ⟨j,hj',rfl⟩
          · exact hd _ _ ha
          exact hj _ _ (fun he => his (he.symm ▸ hj'))
        | algebraMap c => exact Derivation.map_algebraMap _ _
        | add _ _ _ _ h₁ h₂ => rw [map_add,h₁,h₂,zero_add]
        | mul _ _ _ _ h₁ h₂ => rw [Derivation.leibniz,h₁,h₂,smul_zero,smul_zero,zero_add]
      obtain ⟨a,ha,b,hb',hk⟩ := affine_in_generator (B s) (hb _ (hz i)) ht he
      have hv := hx i
      rw [hk,map_add,hu _ ha,zero_add,Derivation.leibniz,hu _ hb',smul_zero,add_zero,smul_eq_mul] at hv
      rw [(mul_eq_zero.mp hv).resolve_right (hi i),zero_mul,add_zero] at hk
      exact ih (hk.symm ▸ ha)
  exact h Finset.univ (hgen _ (hb _) (fun i => Algebra.subset_adjoin
    (.inr ⟨_,Finset.mem_univ i,rfl⟩)) _)

end PhaseTwo.ManuscriptOrbit.Smooth
