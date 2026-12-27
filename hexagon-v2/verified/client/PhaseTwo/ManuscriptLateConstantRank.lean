import PhaseTwo.ManuscriptLateCentral
import CharTwo.VertexOrbitOpenFiberLength
import CharTwo.VertexOrbitOpenFlatCover

/-! # Corollary on translations, flatness from the lengths of the fibers

For the finite map between reduced involution loci we will know that
every closed fiber is a translate of one fixed finite group scheme.
Lifting a basis at a closed point gives local generators by Nakayama.
Constancy of the length makes them linearly independent on this open.
-/
namespace PhaseTwo.ManuscriptLate.LocusDescent
noncomputable section
open CharTwo CharTwo.OrbitOpen
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 900000
variable {K A B : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    (i : B →ₐ[K] A)

private theorem span_away {I : Type} (x : I → A) {r : B}
    (h : letI := i.toAlgebra; ∀ a : A, r • a ∈ Submodule.span B (Set.range x))
    (z : B →ₐ[K] K) (hz : z r ≠ 0) :
    Submodule.span K (Set.range (fun j => fiberQuot i z (x j))) = ⊤ := by
  let := i.toAlgebra
  apply top_unique
  intro a _
  obtain ⟨b,rfl⟩ := fiberQuot_surjective i z a
  have hv (c : B) (y : A) : fiberQuot i z (c • y) = z c • fiberQuot i z y := by
    change fiberQuot i z (i c * y) = _
    rw [map_mul,fiberQuot_apply,Algebra.smul_def]
  have hs := send_span z.toRingHom (fiberQuot i z).toRingHom hv (h b)
  exact unit_mem (isUnit_iff_ne_zero.mpr hz) (by rw [← hv]; exact hs)

variable [IsAlgClosed K] [Algebra.FiniteType K B] [IsDomain A] [IsDomain B]

private theorem local_basis (hf : i.toRingHom.Finite) (hi : Function.Injective i)
    (he : ∀ y z : B →ₐ[K] K, Module.finrank K (fiberRing i y) = Module.finrank K (fiberRing i z))
    (y : B →ₐ[K] K) : ∃ r ∈ charts i, y r ≠ 0 := by
  let := i.toAlgebra
  let : Module.Finite B A := hf
  let := fiber_finite i y hf
  let I := Fin (Module.finrank K (fiberRing i y))
  let b := Module.finBasis K (fiberRing i y)
  choose x hx using fun j : I => fiberQuot_surjective i y (b j)
  have hs : Submodule.span K (Set.range (fun j => fiberQuot i y (x j))) = ⊤ := by
    rw [show (fun j => fiberQuot i y (x j)) = b from funext hx]
    exact b.span_eq
  obtain ⟨r,hr,hcut⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup
    Module.Finite.fg_top le_rfl (fiber_span i y x hs)
  have hn : y r ≠ 0 := by
    have h : y (r-1) = 0 := hr
    rw [map_sub,map_one,sub_eq_zero] at h
    exact h.symm ▸ one_ne_zero
  have hr0 : r ≠ 0 := fun h => hn (by rw [h,map_zero])
  have hspan (a : A) : r • a ∈ Submodule.span B (Set.range x) :=
    hcut (Submodule.smul_mem_pointwise_smul a r ⊤ Submodule.mem_top)
  refine ⟨r,⟨hr0,FreeOn.of_basis i r (fun h => hr0 (hi (h.trans (map_zero _).symm)))
    ⟨I,x,?_,fun a => ⟨1,by rw [pow_one]; exact hspan a⟩⟩⟩,hn⟩
  apply Fintype.linearIndependent_iff.mpr
  intro c hc j
  apply (mul_eq_zero.mp (show r * c j = 0 from ?_)).resolve_left hr0
  apply Chart.detects (K := K)
  intro z
  rw [map_mul]
  by_cases hz : z r = 0
  · rw [hz,zero_mul]
  let := fiber_finite i z hf
  have hl : LinearIndependent K (fun l => fiberQuot i z (x l)) := by
    apply linearIndependent_of_top_le_span_of_card_eq_finrank
    · exact (span_away i x hspan z hz).ge
    exact (Fintype.card_fin _).trans (he y z)
  have hv := congrArg (fiberLinear i z) hc
  rw [map_sum,map_zero] at hv
  simp only [map_smulₛₗ] at hv
  rw [Fintype.linearIndependent_iff.mp hl (fun l => z (c l)) hv j,mul_zero]

theorem fppf (hf : i.toRingHom.Finite) (hi : Function.Injective i)
    (he : ∀ y z : B →ₐ[K] K, Module.finrank K (fiberRing i y) = Module.finrank K (fiberRing i z)) :
    Fppf i.toRingHom := by
  have h : Ideal.span (charts i) = ⊤ := by
    by_contra h
    obtain ⟨I,hI,hsub⟩ := Ideal.exists_le_maximal _ h
    obtain ⟨y,hy⟩ := Vertex.maximal_character K I
    obtain ⟨r,hr,hn⟩ := local_basis i hf hi he y
    exact hn (RingHom.mem_ker.mp (hy.symm ▸ hsub (Ideal.subset_span hr)))
  have hc : Covers i (charts i) := by
    rw [Covers,← Ideal.map_span,h,Ideal.map_top]
  have hid : Covers (AlgHom.id K B) (charts i) := by
    change Ideal.span (id '' charts i) = ⊤
    rwa [Set.image_id]
  let := i.toAlgebra
  let := Algebra.FiniteType.isNoetherianRing K B
  refine ⟨⟨flat_of_cover hc,?_⟩,RingHom.FinitePresentation.of_finiteType.mp hf.finiteType⟩
  intro M _ _
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  apply hid.vanish
  intro s hs
  exact chart_pure hs.2 (fun e => hs.1 (hi (e.trans (map_zero _).symm))) x hx

end
end PhaseTwo.ManuscriptLate.LocusDescent
