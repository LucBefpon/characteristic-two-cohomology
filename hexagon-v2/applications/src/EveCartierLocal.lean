import EveCartierDescent
import EveCartierSource

/-!
# The central projection on the localization sheaf

Every square on untwisted Tate cohomology is fixed by the full kernel.
Hence projecting a fraction with square denominator amounts to projecting
its numerator. This construction stays in the correct local rings.
-/
noncomputable section
namespace EveCartier.Central
open CharTwo CharTwo.AffineGroup CharTwo.AffineGroup.AlgebraAction CharTwo.Jacobson
open TopologicalSpace Char2Atlas QuotAtlas TargetBridge
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option synthInstance.maxHeartbeats 170000

variable {K A B R E : Type} [Field K] [CommRing A] [Algebra K A]
    [CommRing B] [Algebra K B] [CommRing R] [Algebra K R]
    [Field E] [Algebra K E] [Algebra R E] [IsScalarTower K R E] [IsFractionRing R E]

section Local
variable [IsDomain R] {U : Set R}

/-- An additive map linear over squares extends uniquely by square denominators. -/
theorem localize (E : Type) [Field E] [Algebra R E] [IsFractionRing R E]
    (P : R →+ R) (hs : ∀ b a, P (b^2*a) = b^2*P a) :
    ∃ L : E →+ E, Scales P L := by
  choose a s hn he using fun x : E => clear_square R x
  let L := fun x => algebraMap R E (P (a x)) / algebraMap R E (s x ^ 2)
  have hl : Scales P L := by
    intro x b t ht
    have e : t^2 * a x = s x ^ 2 * b := by
      apply IsFractionRing.injective R E
      rw [map_mul,map_mul,← he,← ht]
      ring
    have h := congrArg P e
    rw [hs,hs] at h
    have hne := denominator_ne_zero E (hn x)
    apply mul_right_cancel₀ hne
    dsimp only [L]
    rw [mul_right_comm,div_mul_cancel₀ _ hne,mul_comm (algebraMap R E (P (a x))),
      mul_comm (algebraMap R E (P b)),← map_mul,← map_mul,h]
  exact ⟨AddMonoidHom.mk' L hl.additive,hl⟩

variable {P : R →+ R} {L : E →+ E}

theorem localize_mul (h : Scales P L) {r : R} (hr : ∀ a, P (r*a) = r*P a) (y : E) :
    L (algebraMap R E r * y) = algebraMap R E r * L y := by
  obtain ⟨a,b,hb,he⟩ := clear_square R y
  apply mul_right_cancel₀ (denominator_ne_zero E hb)
  rw [h _ (r*a) b (by rw [mul_assoc,he,map_mul]),mul_assoc,h _ _ _ he,hr,map_mul]

theorem localize_idem (h : Scales P L) (hp : ∀ a, P (P a) = P a) (y : E) :
    L (L y) = L y := by
  obtain ⟨a,b,hb,he⟩ := clear_square R y
  apply mul_right_cancel₀ (denominator_ne_zero E hb)
  rw [h _ _ _ (h _ _ _ he),hp,h _ _ _ he]

omit [IsDomain R] in
private theorem local_mem (h : Scales P L) (p : PrimeSpectrum R) (y : E)
    (hy : y ∈ Base.rings K R E p) : L y ∈ Base.rings K R E p := by
  obtain ⟨b,a,hb,he⟩ := (Base.mem_iff K p y).mp hy
  exact (Base.mem_iff K p _).mpr ⟨b^2,P (a*b),fun e => hb (p.isPrime.mem_of_pow_mem _ e),
    h y (a*b) b (by rw [pow_two,map_mul,← mul_assoc,he,map_mul])⟩

private def onSec (h : Scales P L) (W : Opens (zariski U)) :
    Sec (openRings K E U) W →+ Sec (openRings K E U) W :=
  AddMonoidHom.mk' (fun s => ⟨fun x => L (s.val x), (sec_locally s).map L,
    fun x => local_mem (K := K) h _ _ (sec_mem s x)⟩)
    (fun a b => sec_ext fun x => map_add L (a.val x) (b.val x))

/-- Apply the localized projection on the actual open-spectrum sections. -/
def onOpen (h : Scales P L) (W : Opens (zariski U)) :
    (openSpec K (zariski U)).obj W →+ (openSpec K (zariski U)).obj W :=
  let e := openCompare K E (U := U) W
  e.symm.toAlgHom.toAddMonoidHom.comp ((onSec h W).comp e.toAlgHom.toAddMonoidHom)

omit [IsDomain R] in
theorem value_onOpen (h : Scales P L) (W : Opens (zariski U))
    (s : (openSpec K (zariski U)).obj W) (x : W) :
    value K E W (onOpen h W s) x = L (value K E W s x) := by
  let e := openCompare K E (U := U) W
  change (e (e.symm (onSec h W (e s)))).val x = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

omit [IsDomain R] in
theorem onOpen_res (h : Scales P L) {W V : Opens (zariski U)} (i : V ≤ W)
    (s : (openSpec K (zariski U)).obj W) :
    (openSpec K (zariski U)).res i (onOpen h W s) =
      onOpen h V ((openSpec K (zariski U)).res i s) := by
  apply (openCompare K E (U := U) V).injective
  apply sec_ext
  intro x
  change value K E W (onOpen h W s) (Opens.inclusion i x) = value K E V (onOpen h V _) x
  rw [value_onOpen,value_onOpen]
  rfl

end Local

variable [CharP K 2] [IsAlgClosed K] [Algebra.FiniteType K A]
    {H : AffineGroup K A} {G : AffineGroup K B} {π : H.Hom G} {F : H.Flag}

theorem square_fixed (red : H.Reductive) (hπ : CentralIsogeny π) (x : Untwist K H.T) :
    x^2 ∈ π.kernelFixed (H.tateUntwist red.smooth) := by
  let : CharP H.T 2 := tate_char red
  let f : H.T →ₐ[K] Untwist K H.T :=
    { (Untwist.of K H.T).toRingHom.comp (frobenius H.T 2) with
      commutes' := fun c => by
        change Untwist.of K H.T ((algebraMap K H.T c)^2) = _
        rw [←map_pow,Untwist.algebraMap_eq] }
  have e : H.tateAction.Equivariant (H.tateUntwist red.smooth) f := by
    apply equivariant_of_points (H.separating_of_smooth red.smooth)
    intro g y
    unfold tateUntwist
    rw [untwist_act]
    change Untwist.of K H.T (H.tateAction.act g (y^2)) = Untwist.of K H.T ((H.tateAction.act g y)^2)
    rw [map_pow]
  have h : x.val ∈ π.kernelFixed H.tateAction := by rw [hπ.kernelFixed_tate red]; trivial
  intro D _ _ p c hc
  exact (DFunLike.congr_fun (e p c) x.val).trans (h D (p.comp f) c hc)

/-- Existence of the sheaf projection in every fraction field. -/
theorem local_project (red : H.Reductive) (hπ : CentralIsogeny π) (d : F.Data)
    (E : Type) [Field E] [Algebra (Untwist K H.T) E] [IsFractionRing (Untwist K H.T) E] :
    ∃ L : E →+ E, Scales (project (H.tateUntwist red.smooth) red hπ d).toAddMonoidHom L := by
  let : IsDomain (Untwist K H.T) := ((CharTwo.theoremA K).at_group H red).tate_ring.domain
  exact localize E _ fun b => project_mul _ red hπ d (square_fixed red hπ b)

#print axioms localize
#print axioms localize_mul
#print axioms localize_idem
#print axioms value_onOpen
#print axioms onOpen_res
#print axioms square_fixed
#print axioms local_project
end EveCartier.Central
end
