import PhaseTwo.OrbitGroundFaceRational

/-! # Surviving degrees and the subspace cut out by the discarded projections -/

namespace PhaseTwo.OrbitGroundFace
noncomputable section
open CharTwo GaloisAction GaloisBlock
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 520000
variable {K E R S I : Type} [Field K] [Field E] [Algebra K E]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {s : System K E R I} {f : R →ₐ[K] S} {P : Set I}


theorem degree_over {δ : Type} {D : δ → Submodule K R} {d : I → δ}
    (hd : s.Grade D d) (k : δ) (z : E ⊗[K] R) :
    z ∈ (D k).baseChange E ↔ ∀ i, d i ≠ k → s.pr i z = 0 := by
  classical
  refine ⟨fun h i => hd.away i k z h,fun h => ?_⟩
  have ht := GaloisBlock.reconstruct s.pr s.idem s.disjoint s.separate z
    (S := (s.finite z).toFinset) (fun _ hi => (Set.Finite.mem_toFinset _).mpr hi)
  rw [← ht]
  refine Submodule.sum_mem _ fun i hi => ?_
  have he : d i = k := Classical.byContradiction fun hn =>
    (Set.Finite.mem_toFinset _).mp hi (h i hn)
  rw [← he]
  exact hd.layer i z

structure Supports [Add I] (s : System K E R I) (f : R →ₐ[K] S)
    (P : Set I) (V : ℕ → Submodule K S) (d : I → ℕ) : Prop where
  cut : Cut s f P
  degree : ∀ q z, extendMap E f z ∈ (V q).baseChange E ↔
    ∀ i ∈ P, d i ≠ q → s.pr i z = 0
  one : ∀ i ∉ P, s.pr i 1 = 0
  add : ∀ i ∈ P, ∀ j ∈ P, i+j ∈ P

variable [FiniteDimensional K E] [IsGalois K E] [Add I]
    {D : ℕ → Submodule K R} {V : ℕ → Submodule K S} {d : I → ℕ}
    (h : Supports s f P V d) (hd : s.Grade D d)
include h hd

theorem Supports.degree_select (q : ℕ) (x : R) :
    f x ∈ V q ↔ s.select (active s P) x ∈ D q := by
  rw [← GaloisProjection.one_mem E,← GaloisProjection.one_mem E (D q),
    ← extendMap_tmul,h.degree,degree_over hd]
  constructor
  · intro hv i hi
    rw [h.cut.read_select]
    split
    · next hx => exact hv i hx hi
    · rfl
  intro hv i hi ht
  have he := hv i ht
  rwa [h.cut.read_select,ite_eq_left hi] at he

theorem Supports.degrees (q : ℕ) (hf : Function.Surjective f) :
    (D q).map f.toLinearMap = V q := by
  apply le_antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [← GaloisProjection.one_mem E]
    change extendMap E f ((1:E) ⊗ₜ[K] x) ∈ _
    rw [h.degree]
    exact fun i _ => hd.away i q _ ((GaloisProjection.one_mem E _ x).mpr hx)
  intro y hy
  obtain ⟨x,rfl⟩ := hf y
  exact ⟨_,(h.degree_select hd q x).mp hy,h.cut.fix x⟩

end
end PhaseTwo.OrbitGroundFace
