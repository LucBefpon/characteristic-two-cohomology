import SpringerLocalFrames

/-!
# Recovering every fractional line from global sections

On each member of a principal-open atlas a local section extends after
multiplication by some power of f. Quasicompactness of Spec R makes
one exponent work at all primes. Local inversion of f gives the converse.
-/
noncomputable section
namespace SpringerAffine.Fractional
open PrimeSpectrum TopologicalSpace
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 110000

variable {R : Type} [CommRing R] [IsDomain R] {U V : Open R} {p : Space R}
    {x y : F R} {f : R} (S : Fractional R)

theorem local_clear (hx : x ∈ S.space (basicOpen f)) (p : Space R) :
    ∃ (n : ℕ) (U : Open R), p ∈ U ∧ f^n • x ∈ S.space U := by
  obtain ⟨V,hp,a,ha⟩ := S.chart p
  obtain ⟨g,hg,hsub⟩ := basic_near hp
  have ht := (ha.iff_div ((basicOpen_mul_le_right f g).trans hsub)).mp
    (S.shrink (basicOpen_mul_le_left f g) hx)
  obtain ⟨n,hn⟩ := on_basic.mp ht
  rw [mul_pow,mul_comm,mul_smul] at hn
  refine ⟨n,basicOpen g,hg,(ha.iff_div hsub).mpr ?_⟩
  rw [Algebra.smul_def,mul_div_assoc,← Algebra.smul_def]
  exact on_basic.mpr ⟨n,hn⟩

def locus (x : F R) : Set (Space R) := {p | ∃ U : Open R, p ∈ U ∧ x ∈ S.space U}

theorem open_locus (x : F R) : IsOpen (S.locus x) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  rintro p ⟨U,hp,hu⟩
  exact ⟨U,fun _ h => ⟨U,h,hu⟩,U.isOpen,hp⟩

theorem monotone_locus (f : R) (x : F R) : Monotone (fun n : ℕ => S.locus (f^n • x)) := by
  intro m n h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rintro p ⟨U,hp,hu⟩
  exact ⟨U,hp,by rw [pow_add,mul_comm,mul_smul]; exact (S.space U).smul_mem _ hu⟩

theorem clear (hx : x ∈ S.space (basicOpen f)) : ∃ n : ℕ, f^n • x ∈ S.space ⊤ := by
  have h : Set.univ ⊆ ⋃ n : ℕ, S.locus (f^n • x) := by
    intro p _
    obtain ⟨n,U,hp,hu⟩ := S.local_clear hx p
    exact Set.mem_iUnion.mpr ⟨n,U,hp,hu⟩
  obtain ⟨n,hn⟩ := isCompact_univ.elim_directed_cover _ (fun _ => S.open_locus _) h
    (S.monotone_locus f x).directed_le
  refine ⟨n,S.assemble ?_⟩
  intro p _
  obtain ⟨U,hp,hu⟩ := hn (Set.mem_univ p)
  exact ⟨U,hp,le_top,hu⟩

theorem cancel_scalar (h : U ≤ basicOpen f) (hx : f • x ∈ S.space U) : x ∈ S.space U := by
  apply S.assemble
  intro p hp
  obtain ⟨V,hp',a,ha⟩ := S.chart p
  refine ⟨U ⊓ V,⟨hp,hp'⟩,inf_le_left,(ha.iff_div inf_le_right).mpr ?_⟩
  apply cancel (inf_le_left.trans h)
  rw [Algebra.smul_def,← mul_div_assoc,← Algebra.smul_def]
  exact (ha.iff_div inf_le_right).mp (S.shrink inf_le_left hx)

theorem recover (U : Open R) : S.space U = On (S.space ⊤) U := by
  apply le_antisymm
  · intro x hx p hp
    obtain ⟨f,hf,hsub⟩ := basic_near hp
    obtain ⟨n,hn⟩ := S.clear (S.shrink hsub hx)
    exact ⟨_,away_pow hf n,hn⟩
  intro x hx
  apply S.assemble
  intro p hp
  obtain ⟨f,hf,hh⟩ := hx p hp
  exact ⟨U ⊓ basicOpen f,⟨hp,hf⟩,inf_le_left,S.cancel_scalar inf_le_right (S.shrink le_top hh)⟩

theorem multiply (hx : x ∈ Regular U) (hy : y ∈ S.space U) : x*y ∈ S.space U := by
  rw [S.recover U] at hy ⊢
  exact reg_mul hx hy

#print axioms local_clear
#print axioms clear
#print axioms cancel_scalar
#print axioms recover
end SpringerAffine.Fractional
