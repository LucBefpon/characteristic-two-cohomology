import PhaseTwo.ACRootPower

/-!
# Perfect powers along translates of lower unipotent paths

For an odd multiple of a fundamental weight the principal minor of any polynomial
lower unipotent path, with arbitrary constant right translate and generic constant
left translate, is an odd power in the polynomial ring. The proof propagates the
assertion through the simple root generators. Unique factorization clears the
denominator at each step.
-/

namespace CharTwo.PhaseTwo.AC
noncomputable section
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag
open CharTwo.AffineGroup.Flag.Data CharTwo.Symbol
open CharTwo.Extension.Splitting CharTwo.Extension.Integration
open CharTwo.AstraSprint.Lines Polynomial
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {K A : Type} [Field K] [CharP K 2] [IsAlgClosed K]
  [CommRing A] [Algebra K A] [Algebra.FiniteType K A] {G : AffineGroup K A}

open CharTwo.Lattice CharTwo.AffineGroup.Cartier CharTwo.Highest
variable {F : G.Flag} {d : F.Data} {a b lam : F.P}

omit [IsAlgClosed K] [CharP K 2] in
theorem polynomial_power {m : ℕ} (r : ℕ) (hm : m = 2*r+1)
    {p q b : K[X]} (hp : p ≠ 0) (he : b * (p^m)^(2*r) = q^m) :
    ∃ z : K[X], b = z^m := by
  have hh : (p^(2*r))^m * b = q^m := by
    rw [← pow_mul,Nat.mul_comm,pow_mul,mul_comm,he]
  have hd : (p^(2*r))^m ∣ q^m := ⟨b,hh.symm⟩
  obtain ⟨z,hz⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (by omega : m ≠ 0)).mp hd
  rw [hz,mul_pow] at hh
  exact ⟨z,mul_left_cancel₀ (pow_ne_zero _ (pow_ne_zero _ hp)) hh⟩

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2] in
theorem shift_nonzero {f : A} (hf : f ≠ 0) (h : G.Point K) : G.regularR h f ≠ 0 := by
  intro he
  have h' := congrArg (G.regularR h⁻¹) he
  rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel,map_one,one_apply_eq_self,map_zero] at h'
  exact hf h'

def shift (f : A) (g h : G.Point K) : A := G.regularL g⁻¹ (G.regularR h f)

omit [IsAlgClosed K] [Algebra.FiniteType K A] [CharP K 2] in
theorem shift_eval (f : A) (g h y : G.Point K) : y.eval (shift f g h) = (g*y*h).eval f := by
  rw [shift, ← G.regular_apply,G.regular_left,inv_inv,G.regular_right]
  rfl

def PowerPath (f : A) (r : ℕ) (y : G.Point K[X]) (h : G.Point K) : Prop :=
  ∃ c : A, c ≠ 0 ∧ ∀ g : G.Point K, g.eval c ≠ 0 →
    ∃ q : K[X], y.eval (shift f g h) = q^(2*r+1)

variable {f : A} {r : ℕ} {y : G.Point K[X]} {h : G.Point K}

theorem PowerPath.step (red : G.Reductive) (hf : f ≠ 0)
    (hy : Point.specializeAt 0 y = 1) (hh : PowerPath f r y h)
    {P : F.Parameter a} (hP : RootPower f r P) (s : K) :
    PowerPath f r y (h * P.u s) := by
  let := red.domain
  obtain ⟨c,hc,he⟩ := hh
  obtain ⟨d,hd⟩ := hP
  refine ⟨c * G.regularR h f,mul_ne_zero hc (shift_nonzero hf h),fun g hg => ?_⟩
  rw [map_mul] at hg
  obtain ⟨p,hp⟩ := he g (left_ne_zero_of_mul hg)
  have hn : p ≠ 0 := by
    intro hz
    have h0 := congrArg (eval (0 : K)) hp
    rw [← Point.specializeAt_eval,hy,shift_eval,mul_one,hz, eval_pow,eval_zero,
      zero_pow (by omega)] at h0
    apply right_ne_zero_of_mul hg
    rw [← G.regular_apply,G.regular_right]
    exact h0
  apply polynomial_power r rfl hn (q := y.eval (shift f g h) + y.eval (shift d g h) * C s)
  rw [← hp]
  apply Polynomial.funext
  intro t
  simp only [eval_mul,eval_pow,eval_add,eval_C,← Point.specializeAt_eval,shift_eval]
  rw [← mul_assoc]
  exact hd _ _

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem PowerPath.torus (hf : F.Minor lam f) (hh : PowerPath f r y h)
    (t : TorusPoints K F.rank) : PowerPath f r y (h * F.T.τ t) := by
  obtain ⟨c,hc,he⟩ := hh
  refine ⟨c,hc,fun g hg => ?_⟩
  obtain ⟨p,hp⟩ := he g hg
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (character (-lam) t : K)
    (by omega : 0 < 2*r+1)
  refine ⟨C b * p,?_⟩
  rw [mul_pow,← map_pow,hb,← hp]
  apply Polynomial.funext
  intro s
  rw [eval_mul,eval_C,← Point.specializeAt_eval,← Point.specializeAt_eval,shift_eval,
    shift_eval,← mul_assoc,minor_torus hf]

def preserving (f : A) (r : ℕ) (y : G.Point K[X]) : Subgroup (G.Point K) where
  carrier := {u | ∀ h : G.Point K, PowerPath f r y (h*u) ↔ PowerPath f r y h}
  one_mem' := fun h => by rw [mul_one]
  mul_mem' := by
    intro u v hu hv h
    rw [← mul_assoc,hv,hu]
  inv_mem' := by
    intro u hu h
    simpa only [inv_mul_cancel_right] using (hu (h*u⁻¹)).symm

theorem preserving_root (red : G.Reductive) (hf : f ≠ 0)
    (hy : Point.specializeAt 0 y = 1)
    {P : F.Parameter a} (hP : RootPower f r P) (s : K) :
    P.u s ∈ preserving f r y := by
  intro h
  refine ⟨fun h₁ => ?_,fun h₁ => h₁.step red hf hy hP s⟩
  have h₂ := h₁.step red hf hy hP s
  rwa [mul_assoc,← P.add,CharTwo.add_self_eq_zero,P.zero,mul_one] at h₂

omit [CharP K 2] [Algebra.FiniteType K A] in
theorem preserving_torus (hf : F.Minor lam f) : F.T.τ.range ≤ preserving f r y := by
  rintro _ ⟨t,rfl⟩ h
  refine ⟨fun h₁ => ?_,fun h₁ => h₁.torus hf t⟩
  have h₂ := h₁.torus hf t⁻¹
  rwa [map_inv,mul_inv_cancel_right] at h₂

def Multiplicity (d : F.Data) (lam : F.P) (r : ℕ) : Prop :=
  ∀ a ∈ simpleRoots d.roots, Lattice.pair lam (d.coroot a) = 0 ∨
    Lattice.pair lam (d.coroot a) = (↑(2*r+1 : ℕ) : ℤ)

theorem minor_power_path (red : G.Reductive) (hd : d.Dominant lam) (hf : F.Minor lam f)
    (hm : Multiplicity d lam r) (p : d.RootGroups)
    (hy : Point.specializeAt 0 y = 1)
    (hl : ∀ s, G.regularR (Point.specializeAt s y) f = f) (h : G.Point K) :
    PowerPath f r y h := by
  have htop : preserving f r y = ⊤ := by
    apply LeviCheck.Position.simple_generate red d p _ (preserving_torus hf)
    intro a ha hs s
    exact ⟨preserving_root red hf.nonzero hy
      (minor_upper_power red hd hf p ha hs (hm a hs)) s,
      preserving_root red hf.nonzero hy (minor_lower_power hf r _) s⟩
  have hmem : h ∈ preserving f r y := by rw [htop]; exact Subgroup.mem_top _
  have h1 : PowerPath f r y 1 := by
    refine ⟨f,hf.nonzero,fun g _ => ?_⟩
    obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq (g.eval f) (by omega : 0 < 2*r+1)
    refine ⟨C b,Polynomial.funext fun s => ?_⟩
    rw [← Point.specializeAt_eval,shift_eval,mul_one,← G.regular_apply,← G.regular_right,hl,
      eval_pow,eval_C,hb]
    rfl
  simpa only [one_mul] using (hmem 1).mpr h1

end
end CharTwo.PhaseTwo.AC
