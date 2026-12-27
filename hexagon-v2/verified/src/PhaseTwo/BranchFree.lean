import CharTwo.LocalImageDimension
import CharTwo.VertexOrbitOpenGeneric

/-!
# Going down over the free locus

The dimension of a finitely generated domain cannot decrease under
an embedding into another affine domain. We prove this using generic
freeness, prime flags through a rational point and cancellation in a
possibly infinite free module.
-/
namespace PhaseTwo.Branch
open CharTwo CharTwo.Local CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

omit [Algebra K R] [Algebra K B] in
theorem cancel_basis [Algebra R B] [Module.Free R B] (p : Ideal R) [hp : p.IsPrime]
    {r : R} (hr : r ∉ p) {u : B} (h : algebraMap R B r * u ∈ p.map (algebraMap R B)) :
    u ∈ p.map (algebraMap R B) := by
  let b := Module.Free.chooseBasis R B
  have hc (i : Module.Free.ChooseBasisIndex R B) : b.repr u i ∈ p := by
    have he := coord_mem_map b p _ i h
    rw [← Algebra.smul_def, map_smul, smul_eq_mul] at he
    exact (hp.mem_or_mem he).resolve_left hr
  rw [← b.linearCombination_repr u,Finsupp.linearCombination_apply,Finsupp.sum]
  apply sum_mem
  intro i _
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (hc i))

variable {f : R →ₐ[K] B} {s : R}

theorem cancel_away (hf : FreeOn f s) (p : Ideal R) [hp : p.IsPrime]
    (hs : s ∉ p) {r : R} (hr : r ∉ p) {u : B} (h : f r * u ∈ p.map f) :
    ∃ n : ℕ, f s ^ n * u ∈ p.map f := by
  let S := Localization.Away s
  let T := Localization.Away (f s)
  let := (away f s).toAlgebra
  let : Module.Free S T := hf
  let l := algebraMap R S
  let m := algebraMap B T
  let p' := p.map l
  have hdis := (Ideal.disjoint_powers_iff_notMem s hp.isRadical).mpr hs
  let : p'.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint (.powers s) S p hp hdis
  have hr' : l r ∉ p' := by
    intro h'
    have he : p'.under R = p := IsLocalization.under_map_of_isPrime_disjoint (.powers s) S hp hdis
    exact hr (he ▸ (show r ∈ p'.under R from h'))
  have hcomm : (algebraMap S T).comp l = m.comp f.toRingHom := RingHom.ext (away_apply f s)
  have hmap : p'.map (algebraMap S T) = (p.map f).map m := by
    unfold p'
    rw [Ideal.map_map,hcomm]
    exact (Ideal.map_map f.toRingHom m).symm
  have hu : m u ∈ p'.map (algebraMap S T) := by
    apply cancel_basis p' hr'
    rw [hmap,show algebraMap S T (l r) = m (f r) from away_apply f s r,← map_mul]
    exact Ideal.mem_map_of_mem m h
  rw [hmap] at hu
  obtain ⟨_,⟨n,rfl⟩,hn⟩ :=
    (IsLocalization.algebraMap_mem_map_algebraMap_iff (.powers (f s)) T _ _).mp hu
  exact ⟨n,hn⟩

theorem going_down_away (hf : FreeOn f s) (p : Ideal R) [hp : p.IsPrime]
    (Q : Ideal B) [hQ : Q.IsPrime] (h : p ≤ Ideal.comap f Q) (hs : f s ∉ Q) :
    ∃ P : Ideal B, P.IsPrime ∧ P ≤ Q ∧ Ideal.comap f P = p := by
  let := f.toAlgebra
  have hle : p.map f ≤ Q := Ideal.map_le_iff_le_comap.mpr h
  have hd : Disjoint (↑(p.map f) : Set B) (outsideProduct p Q) := by
    rw [Set.disjoint_left]
    rintro _ hx ⟨r,hr,u,hu,rfl⟩
    obtain ⟨n,hn⟩ := cancel_away hf p (fun hm => hs (h hm)) hr (u := u) hx
    exact hu ((hQ.mem_or_mem (hle hn)).resolve_left (fun hm => hs (hQ.mem_of_pow_mem n hm)))
  obtain ⟨P,hP,hpP,hdis⟩ := Ideal.exists_le_prime_disjoint _ _ hd
  rw [Set.disjoint_left] at hdis
  refine ⟨P,hP, ?_, le_antisymm ?_ (Ideal.map_le_iff_le_comap.mp hpP)⟩
  · intro u hu
    by_contra hn
    exact hdis hu ⟨1,hp.one_notMem,u,hn,by rw [map_one,one_mul]⟩
  · intro r hr
    by_contra hn
    exact hdis hr ⟨r,hn,1,hQ.one_notMem,by rw [mul_one]; rfl⟩

end
end PhaseTwo.Branch

