import CharTwo.VertexParameterPowers

/-!
# Strong F-regularity implies parameter regularity

For any finite polynomial normalization of a domain, multiplication by
a common nonzero element clears all parameter-power colon modules.
A splitting for that element then cancels each parameter. This is the
colon-capturing argument with all Frobenius exponents explicit.
-/

noncomputable section
namespace CharTwo.Vertex.FRegular

open Regular Stage.Residue

set_option autoImplicit false

variable {R S σ K : Type} [CommRing R] [CommRing S] {e d : ℕ}
    {f g : R →+ R} {c h : R}

/-- An additive map linear from the e-th Frobenius twist. -/
def FLinear (e : ℕ) (f : R →+ R) : Prop :=
  ∀ x y, f (x^(2^e)*y) = x*f y

/-- A splitting of the map sending 1 to c in an iterated Frobenius twist. -/
def SplitAt (c : R) : Prop :=
  ∃ (e : ℕ) (f : R →+ R), FLinear e f ∧ f c = 1

/-- The domain version of strong F-regularity in characteristic two. -/
def Strong (R : Type) [CommRing R] : Prop := ∀ c : R, c ≠ 0 → SplitAt c

theorem FLinear.comp (hf : FLinear e f) (hg : FLinear d g) :
    FLinear (e+d) (f.comp g) := by
  intro x y
  rw [AddMonoidHom.comp_apply,pow_add,pow_mul,hg,hf,AddMonoidHom.comp_apply]

theorem FLinear.scale (hf : FLinear e f) (a : R) :
    FLinear e (f.comp (AddMonoidHom.mulRight a)) := by
  intro x y
  change f ((x^(2^e)*y)*a) = x*f (y*a)
  rw [mul_assoc,hf]

theorem SplitAt.divisor (hh : SplitAt h) (hc : c ∣ h) : SplitAt c := by
  obtain ⟨e,f,hf,he⟩ := hh
  obtain ⟨a,rfl⟩ := hc
  exact ⟨e,_,hf.scale a,he⟩

theorem SplitAt.pull (hh : SplitAt h) (hf : FLinear e f) (hc : f c = h) : SplitAt c := by
  obtain ⟨d,g,hg,he⟩ := hh
  exact ⟨d+e,_,hg.comp hf,by rw [AddMonoidHom.comp_apply,hc,he]⟩

theorem SplitAt.pow (hh : SplitAt h) (n : ℕ) : SplitAt (h^n) := by
  induction n with
  | zero => rw [pow_zero];exact hh.divisor (one_dvd _)
  | succ n ih =>
    obtain ⟨e,f,hf,he⟩ := hh
    have hy : f (h^(n*2^e+1)) = h^n := by rw [pow_succ,pow_mul,hf,he,mul_one]
    have hn : n ≤ n * 2^e := Nat.le_mul_of_pos_right _ (by positivity)
    exact (ih.pull hf hy).divisor (pow_dvd_pow h (Nat.succ_le_succ hn))

theorem strong_of_powers (hh : SplitAt h)
    (hp : ∀ c : R, c ≠ 0 → ∃ (n e : ℕ) (f : R →+ R), FLinear e f ∧ f c = h^n) :
    Strong R := by
  intro c hc
  obtain ⟨n,e,f,hf,he⟩ := hp c hc
  exact (hh.pow n).pull hf he

/-- Strong F-regularity descends along an additive retraction linear
over the smaller ring. -/
theorem Strong.retract (hs : Strong S) (i : R →+* S) (p : S →+ R)
    (hp : ∀ x y, p (i x * y) = x * p y) (h1 : p 1 = 1) : Strong R := by
  intro c hc
  have h0 : i c ≠ 0 := by
    intro he
    have hv := hp c 1
    rw [he,zero_mul,map_zero,h1,mul_one] at hv
    exact hc hv.symm
  obtain ⟨e,f,hf,he⟩ := hs _ h0
  refine ⟨e,p.comp (f.comp i.toAddMonoidHom),fun x y => ?_,?_⟩
  · change p (f (i (x^(2^e)*y))) = x * p (f (i y))
    rw [map_mul,map_pow,hf,hp]
  change p (f (i c)) = 1
  rw [he,h1]

theorem FLinear.membership (hf : FLinear e f) {r : σ → R} {x : R} {T : Finset σ}
    (hx : x ∈ generated (fun j => r j ^ (2^e)) T) : f x ∈ generated r T := by
  classical
  obtain ⟨a,ha⟩ := write_sum hx
  rw [← ha,map_sum]
  apply Ideal.sum_mem
  intro j hj
  rw [hf]
  exact Ideal.mul_mem_right _ _ (generator_mem r hj)

variable [Field K] [Algebra K R] [CharP R 2] {H : ℤ → R → Prop} {r : σ → R}

theorem Strong.cancel (hs : Strong R) (hr : Free.System K H d r)
    {T : Finset σ} {i : σ} (hi : i ∉ T) (x : R) (hx : r i*x ∈ generated r T) :
    x ∈ generated r T := by
  classical
  obtain ⟨c,hc,hm⟩ := powers hr
  obtain ⟨e,f,hf,he⟩ := hs c hc
  obtain ⟨a,ha⟩ := write_sum hx
  have hp : r i^(2^e)*x^(2^e) ∈ generated (fun j => r j^(2^e)) T := by
    have ht := congrArg (iterateFrobenius R 2 e) ha
    rw [map_sum,map_mul] at ht
    rw [← iterateFrobenius_def,← iterateFrobenius_def,← ht]
    apply Ideal.sum_mem
    intro j hj
    rw [map_mul,iterateFrobenius_def]
    exact Ideal.mul_mem_right _ _ (generator_mem (fun j => r j^(2^e)) hj)
  have h := hf.membership (hm _ T i hi _ hp)
  rw [mul_comm,hf,he,mul_one] at h
  exact h

theorem Strong.chain [Fintype σ] [DecidableEq σ] (hs : Strong R) (hr : Free.System K H d r) :
    Chain r ∅ := by
  suffices aux : ∀ U : Finset σ, Chain r (Finset.univ \ U) by
    simpa only [Finset.sdiff_self] using aux Finset.univ
  intro U
  induction U using Finset.induction_on with
  | empty => rw [Finset.sdiff_empty];exact Chain.done
  | insert i U hi ih =>
    have hm : i ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hi⟩
    rw [Finset.sdiff_insert]
    apply Chain.step i (Finset.notMem_erase _ _)
    · exact hs.cancel hr (Finset.notMem_erase _ _)
    rwa [Finset.insert_erase hm]

end CharTwo.Vertex.FRegular
