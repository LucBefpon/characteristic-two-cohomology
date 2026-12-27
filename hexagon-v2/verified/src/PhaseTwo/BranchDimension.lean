import PhaseTwo.BranchFree

/-!
# Dimension under an inclusion of affine domains
-/
namespace PhaseTwo.Branch
open CharTwo CharTwo.Local CharTwo.OrbitOpen
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {K R B : Type} [Field K] [CommRing R] [CommRing B] [Algebra K R] [Algebra K B]

variable {f : R →ₐ[K] B} {s : R}

theorem chains_away (hf : FreeOn f s) (Q : Ideal B) [hQ : Q.IsPrime] (hs : f s ∉ Q)
    (n : ℕ) (p : Fin (n+1) → PrimeSpectrum R) (hp : StrictMono p)
    (hle : ∀ i, (p i).asIdeal ≤ Ideal.comap f Q) :
    ∃ q : LTSeries (PrimeSpectrum B), q.length = n ∧ q.last.asIdeal ≤ Q ∧
      (p 0).asIdeal ≤ Ideal.comap f q.head.asIdeal := by
  induction n with
  | zero => exact ⟨RelSeries.singleton _ ⟨Q,hQ⟩,rfl,le_rfl,hle 0⟩
  | succ n ih =>
    obtain ⟨q,hq,hQq,hp'⟩ := ih (p ∘ Fin.succ) (hp.comp Fin.strictMono_succ)
      (fun i => hle i.succ)
    have hl : (p 0).asIdeal < Ideal.comap f q.head.asIdeal :=
      lt_of_lt_of_le (show (p 0).asIdeal < (p (Fin.succ 0)).asIdeal from hp (by simp)) hp'
    have hs' : f s ∉ q.head.asIdeal := by
      have h' : q.head ≤ q.last := q.strictMono.monotone (Fin.zero_le _)
      exact fun h => hs (hQq (h' h))
    obtain ⟨P,hP,hleP,he⟩ := going_down_away hf _ _ hl.le hs'
    have hltP : (⟨P,hP⟩ : PrimeSpectrum B) < q.head := by
      apply lt_of_le_not_ge hleP
      intro h
      exact hl.not_ge ((Ideal.comap_mono h).trans he.le)
    refine ⟨q.cons _ hltP, ?_, ?_, ?_⟩
    · change 0 + q.length + 1 = _
      rw [zero_add,hq]
    · rw [RelSeries.last_cons]; exact hQq
    · rw [RelSeries.head_cons]; exact he.ge

variable [IsAlgClosed K] [Algebra.FiniteType K R] [Algebra.FiniteType K B]
    [IsDomain R] [IsDomain B]

theorem dim_mono (hi : Function.Injective f) : ringKrullDim R ≤ ringKrullDim B := by
  obtain ⟨u,hu,hf⟩ := generic_free f hi
  obtain ⟨v,hv⟩ : ∃ v : B →ₐ[K] K, v (f u) ≠ 0 := by
    by_contra! h
    obtain ⟨n,hn⟩ := (Vertex.vanishes_iff_radical K ⊥ (f u)).mp (fun v _ => h v)
    exact (map_ne_zero_iff f hi).mpr hu
      (eq_zero_of_pow_eq_zero (show f u ^ n = 0 from hn))
  let : (RingHom.ker v).IsPrime := RingHom.ker_isPrime _
  let x := v.comp f
  let : (RingHom.ker x).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective x (fun a => ⟨algebraMap K R a,x.commutes a⟩)
  obtain ⟨d,hd⟩ := affine_dim K R
  have hx := closed_point_dim K (RingHom.ker x)
  obtain ⟨p,hp,hp'⟩ := (le_at_dim_iff (RingHom.ker x) (n := d)).mp (by rw [hx,hd])
  obtain ⟨q,hq,_⟩ := chains_away hf (RingHom.ker v) hv p.length p.toFun p.strictMono
    (fun i => le_trans (show (p i).asIdeal ≤ p.last.asIdeal from
      p.strictMono.monotone (Fin.le_last i)) hp')
  rw [hd]
  exact Order.le_krullDim_iff.mpr ⟨q,hq.trans hp⟩

omit [IsAlgClosed K] [Algebra.FiniteType K B] [IsDomain B] in
theorem dim_drop (hs : Function.Surjective f) (hi : ¬ Function.Injective f) :
    ringKrullDim B < ringKrullDim R := by
  apply lt_of_not_ge
  intro hd
  apply hi
  apply Local.injective_of_dim _ hd
  intro p q hpq
  refine lt_of_le_not_ge (Ideal.comap_mono (f := f.toRingHom) hpq.le) ?_
  intro he
  apply hpq.not_ge
  intro a ha
  obtain ⟨r,rfl⟩ := hs a
  exact he ha

end
end PhaseTwo.Branch

