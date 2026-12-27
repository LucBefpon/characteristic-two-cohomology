import EveCartierDegree
import EveCartierVolume

/-!
# One generator, all dense marks and the degree of the volume

The original source uses j, the trace uses σ ∘ j. Inversion takes
the spanning ideal on the trace chart back to the source chart.
-/
noncomputable section
namespace EveCartier
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.OrbitOpen
open CharTwo.AffineGroup.Flag.Data CharTwo.AffineGroup.AlgebraAction
open PhaseTwo.Trace PhaseTwo.ManuscriptEmbedding CanonicalOrbit.Commutator QuotAtlas
open PhaseTwo.ManuscriptPicard (poly canonical)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option synthInstance.maxHeartbeats 185000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
    [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data}
    {p : d.RootGroups} {red : G.Reductive} {j : Untwist K G.T →ₐ[K] A}
    {C : Untwist K G.T →+ Untwist K G.T} {v z : Untwist K G.T}

/-- Both C and z can be kept literally unchanged at every mark. -/
theorem reframe (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (q : d.RootGroups) (hn : q.n^2 = 1) :
    ∃ w, Frame q (G.tateUntwist red.smooth) (G.σ.comp (tateRoot red hn)) C w z := by
  obtain ⟨T,a,u,h⟩ := frame_at red q hn
  obtain ⟨c,_,he⟩ := section_scalar (red := red) h p f.nonzero (frame_highest (red := red) f)
    f.square
  refine ⟨c • a,h.roots,h.chart,f.dual,f.invariant,f.unit,?_,?_,?_,?_,?_,f.common⟩
  · intro g hg
    rw [map_smul,map_smul,h.high g hg]
  · intro t
    rw [map_smul,map_smul,h.weight,smul_comm c]
  · rw [he,smul_pow,h.square,map_smul,smul_mul_assoc,mul_smul_comm,smul_smul,sq]
  · intro t
    rw [he,map_smul,map_smul,h.fixed,smul_comm c]
  obtain ⟨b,hb,ht⟩ := h.trace
  exact ⟨b,hb,by rw [he,map_smul,map_smul,ht,map_smul,smul_comm c]⟩

theorem tate_char (red : G.Reductive) : CharP (Untwist K G.T) 2 := by
  let : IsDomain (Untwist K G.T) := ((CharTwo.theoremA K).at_group G red).tate_ring.domain
  exact charP_of_injective_algebraMap (algebraMap K _).injective 2

theorem dimension (red : G.Reductive) (d : F.Data) :
    ringKrullDim (Untwist K G.T) = ↑d.D :=
  (d.schemeTheoremB red).original.tate_dimension

variable [CharP (Untwist K G.T) 2]

/-- Coverage on all prime ideals of the open specified by JointEightDense,
including the primes which are not closed. -/
theorem open_cover (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (q : d.RootGroups) (hn : q.n^2 = 1) (P : zariski (charts (tateRoot red hn))) :
    ∃ s, symbol (squared C) d.D s ∉ P.val.asIdeal := by
  let := red.domain
  let := finite_untwist_tate red q
  obtain ⟨w,hw⟩ := reframe (red := red) f q hn
  have hs := (symbol_cover red hw (dimension red d)).spans
  have geom := (tate_quotient red q).choose_spec.2.2.2
  obtain ⟨_,_,_,_,_,_,_,_,_,hi,_⟩ := geom
  obtain ⟨Q,hQ⟩ := hi.symm.subset P.property
  by_contra! hz
  have hle : Ideal.span (Set.range (fun s =>
      (G.σ.comp (tateRoot red hn)) (symbol (squared C) d.D s))) ≤
      Ideal.comap G.σ.toRingHom Q.asIdeal := by
    apply Ideal.span_le.mpr
    rintro _ ⟨s,rfl⟩
    change G.σ (G.σ (tateRoot red hn (symbol (squared C) d.D s))) ∈ Q.asIdeal
    rw [G.involutive]
    have h := hz s
    rw [← hQ] at h
    exact h
  have h : G.σ 1 ∈ Q.asIdeal := hle hs
  rw [map_one] at h
  exact Q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)

private theorem iter_degree (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (s : Fin d.D → Untwist K G.T) (w : Fin d.D → ℤ)
    (hs : ∀ i, s i ∈ piece red (w i)) (I : Finset (Fin d.D))
    (m : ℤ) (a : Untwist K G.T) (ha : a ∈ piece red m) :
    iter (squared C) (dirs I s) a ∈ piece red ((∑ i ∈ I, w i) + m - d.D) := by
  have mul {r t : ℤ} {x y : Untwist K G.T} (hx : x ∈ piece red r) (hy : y ∈ piece red t) :
      x*y ∈ piece red (r+t) := by
    change G.untwistPart _ (cupMap red (x*y))
    rw [map_mul]
    exact G.untwistGrading.multiply hx hy
  let : DecidableEq (Fin d.D) := fun i j => Classical.propDecidable (i=j)
  induction I using Finset.induction_on generalizing m a with
  | empty =>
    rw [dirs,Finset.toList_empty,List.map_nil,Finset.sum_empty,zero_add]
    exact trace_square_degree (red := red) f ha
  | @insert i I hi ih =>
    rw [take_slot _ _ (Finset.mem_insert_self _ _),Finset.erase_insert hi,
      delta_apply,Finset.sum_insert hi]
    apply Submodule.sub_mem
    · convert ih _ _ (mul (hs i) ha) using 2
      congr 1
      omega
    convert mul (hs i) (ih m a ha) using 2
    omega

/-- The inverse volume has cup degree −D, with the coordinate differentials
assigned their own cup degrees. Its dual generator therefore has degree D. -/
theorem symbol_degree (f : Frame p (G.tateUntwist red.smooth) j C v z)
    (s : Fin d.D → Untwist K G.T) (w : Fin d.D → ℤ) (hs : ∀ i, s i ∈ piece red (w i)) :
    symbol (squared C) d.D s ∈ piece red ((∑ i, w i) - d.D) := by
  have h1 : (1 : Untwist K G.T) ∈ piece red 0 := by
    change G.untwistPart 0 (cupMap red 1)
    rw [map_one]
    simpa only [map_one] using G.untwistGrading.scalar 1
  simpa only [add_zero,symbol] using iter_degree (red := red) f s w hs Finset.univ 0 1 h1

#print axioms reframe
#print axioms tate_char
#print axioms dimension
#print axioms open_cover
#print axioms symbol_degree
end EveCartier
end
