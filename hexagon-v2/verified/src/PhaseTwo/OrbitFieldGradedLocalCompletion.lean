import PhaseTwo.OrbitFieldGradedLocalJets

/-! # The actual inverse-limit rings and their filtrations -/
namespace PhaseTwo.OrbitFieldGradedLocal
noncomputable section
open CharTwo CharTwo.Symbol Multiplicity
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 780000

variable {K L A B : Type} [Field K] [Field L] [Algebra K L]
    [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {m : Ideal A} {n : Ideal B}

variable {q : A →ₐ[K] K} {p : B →ₐ[K] K}
    {s : Tangent (RingHom.ker q) ≃ₐ[K] Tangent (RingHom.ker p)}


def completion (p : B →ₐ[K] K) : Subalgebra K (∀ n, Jets p n) where
  carrier := {z | ∀ {m n : ℕ} (h : m ≤ n), cut p h (z n) = z m}
  mul_mem' := fun {x y} hx hy _ n h => (map_mul (cut p h) (x n) (y n)).trans
    (congrArg₂ (·*·) (hx h) (hy h))
  add_mem' := fun {x y} hx hy _ n h => (map_add (cut p h) (x n) (y n)).trans
    (congrArg₂ (·+·) (hx h) (hy h))
  algebraMap_mem' := fun a _ _ h => (cut p h).commutes a

def projectJet (p : B →ₐ[K] K) (n : ℕ) : completion p →ₐ[K] Jets p n where
  toFun x := x.val n
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

def complete (p : B →ₐ[K] K) : B →ₐ[K] completion p where
  toFun b := ⟨fun n => jet p n b,fun h => cut_jet _ h _⟩
  map_one' := Subtype.ext (funext fun n => map_one (jet p n))
  map_zero' := Subtype.ext (funext fun n => map_zero (jet p n))
  map_add' x y := Subtype.ext (funext fun n => map_add (jet p n) x y)
  map_mul' x y := Subtype.ext (funext fun n => map_mul (jet p n) x y)
  commutes' c := Subtype.ext (funext fun n => (jet p n).commutes c)

theorem project_complete (p : B →ₐ[K] K) (n : ℕ) (b : B) :
    projectJet p n (complete p b) = jet p n b := rfl

theorem completion_limit (p : B →ₐ[K] K) (g : ∀ n, A →ₐ[K] Jets p n)
    (h : ∀ {m n : ℕ} (hle : m ≤ n), (cut p hle).comp (g n) = g m) :
    ∃! f : A →ₐ[K] completion p, ∀ n, (projectJet p n).comp f = g n := by
  let f : A →ₐ[K] completion p := {
    toFun a := ⟨fun n => g n a,fun hle => DFunLike.congr_fun (h hle) a⟩
    map_one' := Subtype.ext (funext fun n => map_one (g n))
    map_zero' := Subtype.ext (funext fun n => map_zero (g n))
    map_add' x y := Subtype.ext (funext fun n => map_add (g n) x y)
    map_mul' x y := Subtype.ext (funext fun n => map_mul (g n) x y)
    commutes' c := Subtype.ext (funext fun n => (g n).commutes c) }
  exact ⟨f,fun _ => rfl,fun _ hw =>
    AlgHom.ext fun a => Subtype.ext (funext fun n => DFunLike.congr_fun (hw n) a)⟩

variable {e : ∀ n, Jets q n ≃ₐ[K] Jets p n}

def Coordinated.complete (h : Coordinated s e) : completion q ≃ₐ[K] completion p where
  toFun x := ⟨fun n => e n (x.val n),fun {m n} hle =>
    (h.commute hle _).trans (congrArg (e m) (x.property hle))⟩
  invFun y := ⟨fun n => (e n).symm (y.val n),fun {m n} hle => by
    apply (e m).injective
    rw [← h.commute,(e n).apply_symm_apply,(e m).apply_symm_apply]
    exact y.property hle⟩
  left_inv x := Subtype.ext (funext fun n => (e n).symm_apply_apply (x.val n))
  right_inv y := Subtype.ext (funext fun n => (e n).apply_symm_apply (y.val n))
  map_add' x y := Subtype.ext (funext fun n => map_add (e n) (x.val n) (y.val n))
  map_mul' x y := Subtype.ext (funext fun n => map_mul (e n) (x.val n) (y.val n))
  commutes' c := Subtype.ext (funext fun n => (e n).commutes c)

theorem Coordinated.project (h : Coordinated s e) (n : ℕ) (x : completion q) :
    projectJet p n (h.complete x) = e n (projectJet q n x) := rfl

theorem Coordinated.filtered (h : Coordinated s e) (n : ℕ) (x : completion q) :
    h.complete x ∈ RingHom.ker (projectJet p n) ↔ x ∈ RingHom.ker (projectJet q n) := by
  rw [RingHom.mem_ker,RingHom.mem_ker,h.project,map_eq_zero_iff _ (e n).injective]

end
end PhaseTwo.OrbitFieldGradedLocal
