import PhaseTwo.ManuscriptEarlyHullCountable
import PhaseTwo.ManuscriptEarlyHullStrict

/-! # Strict surjectivity and goodness of target and kernel in Lemma 3.1 -/

namespace PhaseTwo.Manuscript.Hull
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Symbol PhaseTwo.HeightKernel CharTwo.ExtensionA204.OrbitAndOrdinary
open scoped TensorProduct DirectSum
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A M N : Type} [Field K] [IsAlgClosed K] [CommRing A] [Algebra K A]
    [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {V : G.Representation M} {Z : G.Representation N}
    {P Q S T U : Submodule K M} {a b : F.P} {m n : ℤ} {x y : M}

variable {f : M →ₗ[K] N} (he : Equivariant V Z f)
include he

omit [IsAlgClosed K] in
theorem exhausted_ker (h : Exhausted V ⊤) : Exhausted V f.ker := by
  obtain ⟨B,hb,he'⟩ := h
  refine ⟨fun n => B n ⊓ f.ker,fun n => ?_,fun x hx => ?_⟩
  · let _ := (hb n).2.1
    refine ⟨inf_le_right,finite_of_le (show B n ⊓ f.ker ≤ B n from inf_le_left),
      fun g x hx => ⟨(hb n).2.2 g _ hx.1,LinearMap.mem_ker.mpr ?_⟩⟩
    rw [he,LinearMap.mem_ker.mp hx.2,map_zero]
  obtain ⟨n,hn⟩ := he' x Submodule.mem_top
  exact ⟨n,hn,hx⟩

omit [IsAlgClosed K] in
theorem exhausted_target (h : Exhausted V ⊤) (ho : Function.Surjective f) :
    Exhausted Z ⊤ := by
  obtain ⟨B,hb,he'⟩ := h
  refine ⟨fun n => (B n).map f,fun n => ?_,fun y _ => ?_⟩
  · let _ := (hb n).2.1
    refine ⟨le_top,Module.Finite.map _ _,?_⟩
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨V.onPoints g x,(hb n).2.2 g x hx,he g x⟩
  obtain ⟨x,rfl⟩ := ho y
  obtain ⟨n,hn⟩ := he' x Submodule.mem_top
  exact ⟨n,x,hn,rfl⟩

variable [CharP K 2] [Algebra.FiniteType K A] (red : G.Reductive)
include red

/-- Lemma 3.1(ii), with the lifting hypothesis imposed separately on
each highest weight space. Surjectivity of f follows from this and
goodness of the source. -/
theorem lemma3_1_highest (ho : HighestSurjective d V Z f)
    (J : GoodFiltrationSub d V ⊤) :
    (∀ m, (d.W V m).map f = d.W Z m) ∧ Function.Surjective f ∧
    Nonempty (GoodFiltrationSub d Z ⊤) ∧ Nonempty (GoodFiltrationSub d V f.ker) := by
  have h := good_full red J
  have hx := good_exhausted red J
  have strict := strict_onto red he ho h
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨m,hm⟩ := d.W_exhaustive Z y
    obtain ⟨x,_,hxy⟩ := (strict m).ge hm
    exact ⟨x,hxy⟩
  exact ⟨strict,onto,full_good red (target_full he ho h) (exhausted_target he hx onto),
    full_good red (kernel_full red he ho h) (exhausted_ker he hx)⟩

/-- Lemma 3.1(ii) for a map surjective on U-invariants. -/
theorem lemma3_1_surjective (d : F.Data) (ho : UpperSurjective F V Z f)
    (J : GoodFiltrationSub d V ⊤) :
    (∀ m, (d.W V m).map f = d.W Z m) ∧ Function.Surjective f ∧
    Nonempty (GoodFiltrationSub d Z ⊤) ∧ Nonempty (GoodFiltrationSub d V f.ker) :=
  lemma3_1_highest he red (highest_surjective he red d ho) J

end
end PhaseTwo.Manuscript.Hull
