import PhaseTwo.ManuscriptSpringerAll
import PhaseTwo.ManuscriptPicardBruhatGenerate
import PhaseTwo.ManuscriptSteinbergRatio
import PhaseTwo.ManuscriptSteinbergTranslate
import PhaseTwo.MinorRatio

/-!
# Translated principal minors across a simple wall

The LDU coordinate is recovered from two differences of weights,
followed by a difference of *squares*. Only the last step uses 2 ≠ 0.
In particular no exponent of a fundamental multiple has to be invertible.
-/

noncomputable section
namespace SpringerPinRatios
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.Flag CharTwo.AffineGroup.Flag.Data
open CharTwo.Lattice CharTwo.Symbol
open _root_.PhaseTwo _root_.PhaseTwo.Manuscript.Forms _root_.PhaseTwo.ManuscriptSpringer
open _root_.PhaseTwo.ManuscriptPicard.Unipotent
open _root_.PhaseTwo.ManuscriptPicard.Unipotent.CrossSection
open scoped Classical Polynomial
set_option autoImplicit false
set_option maxHeartbeats 640000
set_option synthInstance.maxHeartbeats 100000

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    {G : AffineGroup K A} {F : G.Flag} {d : F.Data} {a b : F.P}
    {x y : G.Point K} {f h : A} {n : ℕ}

theorem eval_translate (x y : G.Point K) (f : A) :
    x.eval (G.rightPull y f) = (x * y).eval f := G.regular_right f y x

theorem principal_ne (hf : BigCell.Principal d a f) : f ≠ 0 := by
  intro h
  have hn := hf.one
  rw [h,map_zero] at hn
  exact zero_ne_one hn

variable [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A]

theorem rising_le (g : Geometry d) (hx : x ∈ F.T.rising d.twiceRho) : x ∈ upper d := by
  let U : Subgroup (G.Point K) := { toSubmonoid := upper d, inv_mem' := upper_inv }
  obtain ⟨c⟩ := oppositeCharts g (ManuscriptBound.root_rank g)
  have hu : F.T.rising d.twiceRho ≤ U := by
    apply c.upper.generate
    intro i z
    have hi : c.upper.weight i ∈ d.roots := by rw [c.positive]; exact i.property
    exact upper_parameter d hi (c.upper.q i) z
  exact hu hx

theorem right_upper (g : Geometry d) (hf : BigCell.Principal d a f)
    (hx : x ∈ upper d) : G.rightPull x f = f := by
  apply sub_eq_zero.mp
  apply BigCell.dense g
  intro l hl t u hu
  rw [map_sub,eval_translate,mul_assoc,hf _ hl _ _ ((upper d).mul_mem hu hx),
    hf _ hl _ _ hu,sub_self]

theorem right_torus (g : Geometry d) (hf : BigCell.Principal d a f)
    (s : TorusPoints K F.rank) :
    G.rightPull (F.T.τ s) f = (character a s : K) • f := by
  apply sub_eq_zero.mp
  apply BigCell.dense g
  intro l hl t u hu
  have hv := rising_le g (F.T.rising_normal _ _ (F.T.τ.range.inv_mem ⟨s,rfl⟩) _ (upper_le g hu))
  rw [inv_inv] at hv
  have he : l * F.T.τ t * u * F.T.τ s =
      l * F.T.τ (t*s) * ((F.T.τ s)⁻¹ * u * F.T.τ s) := by rw [map_mul]; group
  rw [map_sub,eval_translate,he,hf _ hl _ _ hv,map_smul,smul_eq_mul,hf _ hl _ _ hu,
    character_mul,Units.val_mul,mul_comm,sub_self]

/-- The normalizations of the two root parameters are those of the signed pin. -/
theorem cross_eval (g : Geometry d) (ha : a ∈ d.roots) (q : Pin d a)
    (hf : BigCell.Principal d b f) (z : Kˣ) :
    (q.plus.u z * q.n).eval f = ↑(z ^ Lattice.pair b (d.coroot a)) := by
  let t := cocharacter (d.coroot a) z
  have ht : cocharacter (d.coroot a) z⁻¹ = t⁻¹ := funext fun _ => inv_zpow _ _
  have he : q.plus.u z * q.n =
      q.minus.u (↑(z⁻¹) : K) * (q.plus.u z)⁻¹ * F.T.τ t := by
    rw [q.gauss,inv_inv,ht,map_inv,mul_inv_cancel_right,inv_mul_cancel_right]
  have hum := BigCell.lower_parameter d ha q.minus (↑(z⁻¹) : K)
  have hu := upper_inv (upper_parameter d ha q.plus z)
  have hm := hf _ hum 1 _ hu
  rw [map_one,mul_one,character_one,Units.val_one] at hm
  rw [he,←eval_translate,right_torus g hf,map_smul,smul_eq_mul,hm,mul_one,character_pair]

/-- Values of the same minor after shifting the simple coordinate and
then crossing the wall. The other upper factors remain in the upper radical. -/
theorem shifted (g : Geometry d) (ha : a ∈ d.roots) (hi : a ∈ simpleRoots d.roots)
    (q : Pin d a) (hl : x ∈ BigCell.lower d) (t : TorusPoints K F.rank)
    (hy : y ∈ F.T.rising (wallLine d a)) (s c : K) (z : Kˣ) (hz : (z : K) = s+c)
    (hf : BigCell.Principal d b f) :
    (x * F.T.τ t * (q.plus.u s * y)).eval (G.rightPull (q.plus.u c * q.n) f) =
      (character b t : K) * ↑(z ^ Lattice.pair b (d.coroot a)) := by
  let S := q.plus.u c * q.n
  have hS : F.LineFixed (wallLine d a) S⁻¹ := by
    unfold S
    rw [mul_inv_rev,Parameter.inv]
    exact (Bruhat.through_wall g hi q).mul (q.plus.line_fixed (on_wall g hi) (-c))
  have hv := preserves hS hy
  rw [inv_inv] at hv
  have hv' := rising_le g (parabolic_le g (ManuscriptBound.root_rank g) hi hv)
  have he : x * F.T.τ t * (q.plus.u s * y) * S =
      x * F.T.τ t * (q.plus.u z * q.n) * (S⁻¹ * y * S) := by
    rw [hz,q.plus.add]
    unfold S
    group
  have h := congrArg (q.plus.u z * q.n).eval (hf.left g x hl t)
  rw [← G.regular_apply,G.regular_left,inv_inv,G.regular_apply,map_smul,smul_eq_mul,
    cross_eval g ha q hf] at h
  rw [eval_translate,he,←eval_translate,right_upper g hf hv',h]

open Polynomial in
theorem avoid_two (P : K[X]) (h : ∀ u : K, u ≠ 0 → u+1 ≠ 0 → P.eval u = 0) : P = 0 := by
  have he : P * X * (X + 1) = 0 := by
    apply Polynomial.funext
    intro u
    rw [eval_mul,eval_mul,eval_add,eval_X,eval_one,eval_zero]
    by_cases hu : u = 0
    · rw [hu,mul_zero,zero_mul]
    by_cases hu' : u+1 = 0
    · rw [hu',mul_zero]
    rw [h u hu hu',zero_mul,zero_mul]
  have ht : (X + 1 : K[X]) ≠ 0 := by
    intro hc
    have hw := congrArg (eval (0 : K)) hc
    rw [eval_add,eval_X,eval_one,zero_add,eval_zero] at hw
    exact one_ne_zero hw
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ht)).resolve_right X_ne_zero

def Sample (q : Pin d a) (x : G.Point K) (t : TorusPoints K F.rank)
    (z w : Kˣ) : Prop :=
  (w : K) = (z : K) + 1 ∧ ∀ b f, BigCell.Principal d b f →
    x.eval f = (character b t : K) ∧
    x.eval (G.rightPull q.n f) = (character b t : K) * ↑(z ^ Lattice.pair b (d.coroot a)) ∧
    x.eval (G.rightPull (q.plus.u 1 * q.n) f) =
      (character b t : K) * ↑(w ^ Lattice.pair b (d.coroot a))

theorem sample_dense (g : Geometry d) (ha : a ∈ d.roots) (hi : a ∈ simpleRoots d.roots)
    (q : Pin d a) (hf : ∀ x t z w, Sample q x t z w → x.eval f = 0) : f = 0 := by
  apply BigCell.dense g
  intro l hl t u hu
  obtain ⟨c⟩ := oppositeCharts g (ManuscriptBound.root_rank g)
  obtain ⟨s,y,hy,rfl⟩ := Bruhat.split (i := ⟨a,ha⟩) g c hi q (upper_le g hu)
  obtain ⟨P,hP⟩ := q.plus.regular (G.rightPull y (G.regularL (l * F.T.τ t)⁻¹ f))
  have hP' (r : K) : P.eval r = (l * F.T.τ t * (q.plus.u r * y)).eval f := by
    rw [hP,eval_translate,← G.regular_apply,G.regular_left,inv_inv,G.regular_apply]
  rw [←hP' s]
  suffices he : P = 0 by rw [he,Polynomial.eval_zero]
  apply avoid_two
  intro r hr hr'
  rw [hP']
  refine hf _ t (Units.mk0 r hr) (Units.mk0 (r+1) hr') ⟨rfl,?_⟩
  intro b k hk
  have hv := rising_le g (parabolic_le g (ManuscriptBound.root_rank g) hi hy)
  refine ⟨hk _ hl _ _ ((upper d).mul_mem (upper_parameter d ha q.plus r) hv),?_,
    shifted g ha hi q hl t hy r 1 _ rfl hk⟩
  simpa only [q.plus.zero,one_mul] using
    shifted g ha hi q hl t hy r 0 (Units.mk0 r hr) (add_zero r).symm hk

omit [IsAlgClosed K] [Algebra.FiniteType K A] [IsDomain A] in
theorem relative_value {c : F.P} {t : TorusPoints K F.rank} {z : Kˣ}
    (hf : x.eval f = (character (c+b) t : K)) (hh : x.eval h = (character b t : K))
    (hf' : x.eval (G.rightPull y f) =
      (character (c+b) t : K) * ↑(z ^ Lattice.pair (c+b) (d.coroot a)))
    (hh' : x.eval (G.rightPull y h) =
      (character b t : K) * ↑(z ^ Lattice.pair b (d.coroot a))) :
    x.eval (G.rightPull y f * h) =
      x.eval (G.rightPull y h * f) * ↑(z ^ Lattice.pair c (d.coroot a)) := by
  rw [map_mul,map_mul,hf,hh,hf',hh',add_pair,zpow_add,Units.val_mul]
  ring

omit [Algebra.FiniteType K A] in
/-- Rational recovery of the root coordinate. Even if the fundamental
multiple is divisible by the characteristic, the two squares suffice. -/
theorem recover [NeZero (2 : K)] (g : Geometry d) (ha : a ∈ d.roots) (q : Pin d a) :
    ∃ v w : A, w ≠ 0 ∧ ∀ x t z u, Sample q x t z u → x.eval v = x.eval w * (z : K) := by
  obtain ⟨b,⟨f,hf⟩,⟨h,hh⟩⟩ := BigCell.ratio g a
  let N := fun y : G.Point K => G.rightPull y f * h
  let D := fun y : G.Point K => G.rightPull y h * f
  let k := q.plus.u 1 * q.n
  have hd (y : G.Point K) : D y ≠ 0 :=
    mul_ne_zero (Minor.right_ne y (principal_ne hh)) (principal_ne hf)
  have ht : algebraMap K A 2 ≠ 0 := fun he =>
    NeZero.ne (2 : K) ((algebraMap K A).injective (he.trans (map_zero _).symm))
  refine ⟨N k * D q.n - N q.n * D k - D q.n * D k,algebraMap K A 2 * D q.n * D k,
    mul_ne_zero (mul_ne_zero ht (hd _)) (hd _),?_⟩
  intro x t z u hs
  obtain ⟨ef,ef₀,ef₁⟩ := hs.2 _ _ hf
  obtain ⟨eh,eh₀,eh₁⟩ := hs.2 _ _ hh
  have h₀ : x.eval (N q.n) = x.eval (D q.n) * (z : K)^2 := by
    have he := relative_value (d := d) (a := a) (z := z) ef eh ef₀ eh₀
    rwa [(d.reflection a ha).1,zpow_ofNat,Units.val_pow_eq_pow_val] at he
  have h₁ : x.eval (N k) = x.eval (D k) * (u : K)^2 := by
    have he := relative_value (d := d) (a := a) (z := u) ef eh ef₁ eh₁
    rwa [(d.reflection a ha).1,zpow_ofNat,Units.val_pow_eq_pow_val] at he
  rw [map_sub,map_sub,map_mul x.eval (N k),map_mul x.eval (N q.n),map_mul x.eval (D q.n),
    map_mul x.eval (algebraMap K A 2 * D q.n),map_mul x.eval (algebraMap K A 2),
    AlgHom.commutes,Algebra.algebraMap_self_apply,h₀,h₁,hs.1]
  ring

theorem simple_ratio [NeZero (2 : K)] (g : Geometry d) (ha : a ∈ d.roots)
    (hi : a ∈ simpleRoots d.roots) (q : Pin d a) (hf : BigCell.Principal d b f)
    (hm : Lattice.pair b (d.coroot a) = 0 ∨ Lattice.pair b (d.coroot a) = (n : ℤ)) :
    Minor.Ratio n f (G.rightPull q.n f) := by
  rcases hm with hm|hm
  · suffices he : G.rightPull q.n f = f by rw [he]; exact Minor.Ratio.refl _ _
    apply sub_eq_zero.mp
    apply sample_dense g ha hi q
    intro x t z u hs
    obtain ⟨e,h₀,_⟩ := hs.2 _ _ hf
    rw [map_sub,e,h₀,hm,zpow_zero,Units.val_one,mul_one,sub_self]
  obtain ⟨v,w,hw,he⟩ := recover g ha q
  refine ⟨v,w,hw,sub_eq_zero.mp ?_⟩
  apply sample_dense g ha hi q
  intro x t z u hs
  obtain ⟨e,h₀,_⟩ := hs.2 _ _ hf
  rw [map_sub,map_mul,map_mul,map_pow,map_pow,e,h₀,hm,zpow_natCast,Units.val_pow_eq_pow_val,
    he x t z u hs,mul_pow]
  ring

theorem translate_ratio [NeZero (2 : K)] (g : Geometry d) (hn : 0 < n)
    (hf : BigCell.Principal d b f)
    (hm : ∀ a ∈ simpleRoots d.roots,
      Lattice.pair b (d.coroot a) = 0 ∨ Lattice.pair b (d.coroot a) = (n : ℤ))
    (x : G.Point K) : Minor.Ratio n f (G.rightPull x f) := by
  obtain ⟨P⟩ := g.pins
  let H := Minor.preserving G (principal_ne hf) hn
  suffices hx : x ∈ H from hx
  apply Bruhat.simple_generate g P H _ _ x
  · rintro y hy
    obtain ⟨_,⟨t,rfl⟩,u,hu,rfl⟩ := F.T.half_mem.mp hy
    apply H.mul_mem
    · obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq (character b t : K) hn
      change Minor.Ratio n f (G.rightPull (F.T.τ t) f)
      refine ⟨algebraMap K A r,1,one_ne_zero,?_⟩
      rw [one_pow,one_mul,← map_pow,hr,← Algebra.smul_def,right_torus g hf]
    · change Minor.Ratio n f (G.rightPull u f)
      rw [right_upper g hf (rising_le g hu)]
      exact Minor.Ratio.refl _ _
  · exact fun a ha hi => simple_ratio g ha hi (P a ha) hf (hm a hi)

theorem translate_power [NeZero (2 : K)] [IsIntegrallyClosed A] (g : Geometry d) (hn : 0 < n)
    (hf : BigCell.Principal d b f)
    (hm : ∀ a ∈ simpleRoots d.roots,
      Lattice.pair b (d.coroot a) = 0 ∨ Lattice.pair b (d.coroot a) = (n : ℤ))
    (x : G.Point K) : ∃ r, G.rightPull x f * f^(n-1) = r^n :=
  Minor.Ratio.clear hn (translate_ratio g hn hf hm x)

#print axioms sample_dense
#print axioms recover
#print axioms translate_ratio
#print axioms translate_power

end SpringerPinRatios
