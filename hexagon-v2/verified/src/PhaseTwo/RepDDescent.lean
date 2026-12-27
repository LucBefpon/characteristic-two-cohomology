import PhaseTwo.RepDKernelLift

/-!
# Descent of étaleness from the kernel of a flat covering

Lift the lower point after pullback to the cover. The discrepancy in
the original quotient lies in the kernel, so correct it there. Uniqueness
on the double overlap supplies the descent condition.
-/

noncomputable section
namespace PhaseTwo.Rep
open CharTwo CharTwo.AffineGroup
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {K A B R S : Type} [Field K] [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    [CommRing R] [Algebra K R] [CommRing S] [Algebra K S]
    {L : AffineGroup K B} {H : AffineGroup K A} {π : L.Hom H}

open _root_.PhaseTwo.Etale CharTwo.OrbitOpen


variable {T U : Type} [CommRing T] [Algebra K T] [CommRing U] [Algebra K U]
    {i : R →ₐ[K] T} {z : R →ₐ[K] S} {j : S →ₐ[K] U} {w : T →ₐ[K] U}

theorem kernel_lift_compatible (h : KernelLifts π) (hz : Function.Surjective z)
    (hn : IsNilpotent (RingHom.ker z)) (sq : Cartesian i z j w)
    (a : H.Point R) (x : L.Point S) (c : L.Point T)
    (ha : π.point c = Point.extend i a)
    (hx : Point.extend w c = Point.extend j x) : Compatible i c.eval := by
  intro D _ _ u v huv
  obtain ⟨E,_,_,l,q,hs,hq,hq'⟩ := nil_square (u.comp i) hz hn
  have he (f : T →ₐ[K] D) (hf : u.comp i = f.comp i) :
      Point.extend q (Point.extend f c) = Point.extend l x := by
    obtain ⟨r,⟨hr,hr'⟩,_⟩ := sq.lift l (q.comp f) (by rw [hs.square,hf,AlgHom.comp_assoc])
    change Point.extend (q.comp f) c = _
    rw [← hr']
    change Point.extend r (Point.extend w c) = _
    rw [hx]
    change Point.extend (r.comp j) x = _
    rw [hr]
  have hp : π.point (Point.extend u c) = π.point (Point.extend v c) := by
    change Point.extend u (π.point c) = Point.extend v (π.point c)
    rw [ha]
    change Point.extend (u.comp i) a = Point.extend (v.comp i) a
    rw [huv]
  exact congrArg Point.eval
    (kernel_lift_unique h hq hq' ((he u rfl).trans (he v huv).symm) hp)

theorem descends_kernel_lift (h : KernelLifts π) (hz : Function.Surjective z)
    (hn : IsNilpotent (RingHom.ker z)) (sq : Cartesian i z j w) (hi : Fppf i.toRingHom)
    (a : H.Point R) (x : L.Point S) (c : L.Point T)
    (ha : π.point c = Point.extend i a)
    (hx : Point.extend w c = Point.extend j x) :
    ∃! b : B →ₐ[K] R, z.comp b = x.eval ∧ b.comp π.pull = a.eval := by
  have ht : Compatible i c.eval := kernel_lift_compatible h hz hn sq a x c ha hx
  obtain ⟨b,hb,_⟩ := hi.descend c.eval ht
  have he : z.comp b = x.eval := by
    have e : j.comp (z.comp b) = j.comp x.eval := by
      rw [← AlgHom.comp_assoc,sq.square,AlgHom.comp_assoc,hb]
      exact congrArg Point.eval hx
    exact AlgHom.ext fun a => nil_detects hi sq (DFunLike.congr_fun e a)
  have hf : b.comp π.pull = a.eval := by
    have e : i.comp (b.comp π.pull) = i.comp a.eval := by
      rw [← AlgHom.comp_assoc,hb]
      exact congrArg Point.eval ha
    exact AlgHom.ext fun a => hi.injective (DFunLike.congr_fun e a)
  refine ⟨b,⟨he,hf⟩,?_⟩
  rintro d ⟨hd,hd'⟩
  exact congrArg Point.eval (kernel_lift_unique h hz hn (u := ⟨d⟩) (v := ⟨b⟩)
    (Point.ext (hd.trans he.symm)) (Point.ext (hd'.trans hf.symm)))

theorem lifts_of_kernel (hπ : Fppf π.pull.toRingHom) (h : KernelLifts π) : Lifts π.pull := by
  intro R S _ _ _ _ z hz hn a b hb
  let x : L.Point S := ⟨b⟩
  let y : H.Point R := ⟨a⟩
  have hx : π.point x = Point.extend z y := Point.ext hb.symm
  obtain ⟨T,_,_,i,u,hi,hc⟩ := fppf_square hπ a
  let v : L.Point T := ⟨u⟩
  have hv : π.point v = Point.extend i y := Point.ext hc.square.symm
  obtain ⟨U,_,_,j,w,sq,hw,hw'⟩ := nil_square i hz hn
  have he : π.point (Point.extend j x) = Point.extend w (π.point v) := by
    change Point.extend j (π.point x) = _
    rw [hx,hv]
    change Point.extend (j.comp z) y = Point.extend (w.comp i) y
    rw [sq.square]
  obtain ⟨c,hc',hc''⟩ := kernel_lift_correct h hw hw' v (Point.extend j x) he
  exact descends_kernel_lift h hz hn sq hi y x c (hc''.trans hv) hc'


end PhaseTwo.Rep
