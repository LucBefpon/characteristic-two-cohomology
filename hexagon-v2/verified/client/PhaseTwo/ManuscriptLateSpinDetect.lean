import PhaseTwo.ManuscriptLateSpinFrame

/-! # Corollary 12.4, the rank locus inside the symplectic coordinate ring -/
namespace PhaseTwo.ManuscriptLate.Spin
open SO
noncomputable section
open Finset Minors
open Pf (pointP Mat Alternating Cuts)
open CharTwo.ExtensionA204.ConcreteExamples
set_option autoImplicit false
set_option maxHeartbeats 960000
variable {α β R S K : Type} [CommRing R] [CommRing S] [Field K] {n r : ℕ}
variable {P : Mat n R} {v : Letter n → R} {alt : Bool}
open scoped Matrix
open Pf (Rect select Polys evaluation pointV)
open CharTwo.AffineGroup.Representation
attribute [local instance] Sp.finite
variable [CharP K 2] [IsAlgClosed K]
local instance coord_dom : IsDomain (Sp.Coord K n) := (Sp.reductive K n).domain
local instance coord_char : CharP (Sp.Coord K n) 2 :=
  charP_of_injective_algebraMap (algebraMap K _).injective 2


omit [CharP K 2] [IsAlgClosed K] in
theorem test_at (g : Sp.Mat n K) (r : ℕ) (alt : Bool) (z : Polys K n) :
    Sp.evaluate K g (test (generic K n) r alt z) = test g r alt z := by
  rw [← AlgHom.comp_apply,test_map,map_generic]

theorem test_ker (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) (alt : Bool) :
    RingHom.ker (test (generic K n) r alt (K := K)) = locusIdeal K n r alt := by
  ext z
  constructor
  · intro h
    rw [rank_ideal]
    apply detects
    intro g
    rw [← test_at,RingHom.mem_ker.mp h,map_zero]
  intro h
  apply separated
  intro g
  rw [map_zero,test_at]
  have hr := Sp.origin_rank g r
  exact (locus_test K z).mp h _ _ (rank_point_iff.mpr
    (Pf.point_cuts hr.1 hr.2.1 hr.2.2 alt))

theorem frob_surjective (g : Sp.Mat n K) : ∃ h, Sp.Mat.map n (frobenius K 2) h = g := by
  let p := frobenius K 2
  have hs : Function.Surjective p := fun x =>
    IsAlgClosed.exists_pow_nat_eq x (by decide : 0 < 2)
  let f := RingEquiv.ofBijective p ⟨p.injective,hs⟩
  exact ⟨Sp.Mat.map _ f.symm.toRingHom g,Subtype.ext
    (Matrix.ext fun i j => f.apply_symm_apply (g.val i j))⟩

theorem sample_ker (K : Type) [Field K] [CharP K 2] [IsAlgClosed K] (n r : ℕ) (alt : Bool) :
    RingHom.ker (sample (generic K n) r alt (K := K)) = locusIdeal K n r alt := by
  rw [← test_ker]
  ext z
  constructor
  · intro h
    apply separated
    intro g
    rw [map_zero,test_at,test_eq,← eval_sample,AlgHom.comp_apply,RingHom.mem_ker.mp h,map_zero]
  intro h
  apply separated
  intro g
  obtain ⟨m,rfl⟩ := frob_surjective g
  rw [map_zero,← AlgHom.comp_apply,eval_sample,← test_eq,← test_at,RingHom.mem_ker.mp h,map_zero]

variable (K n r alt)
abbrev proj := Ideal.Quotient.mkₐ K (locusIdeal K n r alt)

def pull : Locus K n r alt →ₐ[K] Sp.Coord K n :=
  Ideal.Quotient.liftₐ _ (sample (generic K n) r alt) (fun _ h => (sample_ker K n r alt).ge h)

def twisted : Locus K n r alt →ₐ[K] Sp.Coord K n :=
  Ideal.Quotient.liftₐ _ (test (generic K n) r alt) (fun _ h => (test_ker K n r alt).ge h)

theorem twisted_injective : Function.Injective (twisted K n r alt) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ a
  exact Ideal.Quotient.eq_zero_iff_mem.mpr ((test_ker K n r alt).le ha)

def twist := Sp.evaluate K (Sp.Mat.map n (frobenius (Sp.Coord K n) 2) (generic K n))

theorem twist_pull (a : Locus K n r alt) :
    twist K n (pull K n r alt a) = twisted K n r alt a := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mkₐ_surjective K _ a
  change twist K n (sample (generic K n) r alt z) = test (generic K n) r alt z
  rw [twist,← AlgHom.comp_apply,eval_sample]
  apply separated
  intro g
  have he : Sp.Mat.map n (Sp.evaluate K g).toRingHom
      (Sp.Mat.map n (frobenius (Sp.Coord K n) 2) (generic K n)) =
      Sp.Mat.map n (frobenius K 2) g := by
    apply Subtype.ext
    ext i j
    change Sp.evaluate K g ((Sp.entry K n i j)^2) = (g.val i j)^2
    rw [map_pow,Sp.eval_entry]
  rw [test_at,test_eq,← AlgHom.comp_apply,sample_map,he]

end
end PhaseTwo.ManuscriptLate.Spin
