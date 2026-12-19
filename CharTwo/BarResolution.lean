import CharTwo.BarContract

/-!
# An actual injective resolution of the augmentation module

The terms carry left actions of the augmented algebra. The statements
`exact_first` and `exact_next` are equalities of submodules. The
cochain identification `homEquiv` is the map into the resolution from
the trivial module, and `homEquiv_d` identifies the differentials.
-/
namespace CharTwo.Bar.Resolution
noncomputable section
variable {K A : Type} [Field K] [Ring A] [Algebra K A] (ε : A →ₐ[K] K)

/-- The trivial left module, with action through the augmentation. -/
def Ground (_ε : A →ₐ[K] K) := K

instance : AddCommGroup (Ground ε) := inferInstanceAs (AddCommGroup K)
instance : Module K (Ground ε) := inferInstanceAs (Module K K)
instance : Module A (Ground ε) := Module.compHom K ε.toRingHom

def val (c : Ground ε) : K := c

def generator : Ground ε := (1 : K)

@[simp] theorem val_generator : val ε (generator ε) = 1 := rfl
@[simp] theorem val_act (a : A) (c : Ground ε) : val ε (a • c) = ε a * val ε c := rfl

instance : IsScalarTower K A (Ground ε) :=
  IsScalarTower.of_algebraMap_smul fun c x => by
    change ε (algebraMap K A c) * val ε x = c * val ε x
    rw [AlgHom.commutes]; rfl

theorem generator_smul (c : Ground ε) : val ε c • generator ε = c :=
  show val ε c * 1 = val ε c from mul_one _

theorem generator_act (a : A) : a • generator ε = ε a • generator ε := rfl

/-- From a cochain to the corresponding map out of the trivial module. -/
def hom (f : C ε) : Ground ε →ₗ[A] I ε where
  toFun c := val ε c • embed ε f
  map_add' c b := add_smul (val ε c) (val ε b) _
  map_smul' a c := by
    change val ε (a • c) • embed ε f = a • (val ε c • embed ε f)
    rw [val_act, smul_comm a, embed_act, mul_comm, mul_smul]

@[simp] theorem hom_generator (f : C ε) : hom ε f (generator ε) = embed ε f := one_smul K _

theorem invariant_of_hom (T : Ground ε →ₗ[A] I ε) : T (generator ε) =
    embed ε (T (generator ε) 1) := by
  apply (invariant_iff ε _).mp
  intro a
  rw [← map_smul, generator_act, T.map_smul_of_tower]

/-- Normalized bar cochains compute maps from the trivial module into
the total injective resolution. -/
def homEquiv : C ε ≃ₗ[K] (Ground ε →ₗ[A] I ε) where
  toFun := hom ε
  invFun T := T (generator ε) 1
  left_inv f := by simp only [hom_generator, embed_one_apply]
  right_inv T := by
    apply LinearMap.ext
    intro c
    change val ε c • embed ε (T (generator ε) 1) = T c
    rw [← invariant_of_hom, ← T.map_smul_of_tower, generator_smul]
  map_add' f g := by
    apply LinearMap.ext
    intro c
    change val ε c • embed ε (f+g) = val ε c • embed ε f + val ε c • embed ε g
    rw [map_add, smul_add]
  map_smul' r f := by
    apply LinearMap.ext
    intro c
    change val ε c • embed ε (r • f) = r • val ε c • embed ε f
    rw [map_smul, smul_comm]

theorem homEquiv_degree {n : ℕ} {f : C ε} :
    f ∈ piece K (V ε) n ↔ ∀ c, homEquiv ε f c ∈ term ε n := by
  constructor
  · intro hf c
    exact (term ε n).smul_of_tower_mem (val ε c) (embed_mem ε hf)
  · intro h
    have hh := h (generator ε)
    change hom ε f (generator ε) ∈ term ε n at hh
    rw [hom_generator] at hh
    simpa only [embed_one_apply] using (mem_term ε).mp hh 1

/-- The augmentation into the zeroth term. -/
def start : Ground ε →ₗ[A] term ε 0 :=
  (hom ε 1).codRestrict _ ((homEquiv_degree ε).mp one_mem_piece)

theorem start_val (c : Ground ε) : (start ε c).val = val ε c • η ε := rfl

theorem start_injective : Function.Injective (start ε) := by
  intro c b h
  have he := congrArg (fun x : term ε 0 => x.val 1 []) h
  change val ε c = val ε b
  simpa only [start_val, Coind.smul_apply, η_one, Cochain.smul_apply, Cochain.one_apply,
    Raw.unit_nil, smul_eq_mul, mul_one] using he

variable [Module.Finite K A]

/-- The differential on maps from the trivial module. -/
theorem homEquiv_d (f : C ε) :
    homEquiv ε (d K (V ε) f) = (δ ε).comp (homEquiv ε f) := by
  apply LinearMap.ext
  intro c
  change val ε c • embed ε (d K (V ε) f) = δ ε (val ε c • embed ε f)
  rw [LinearMap.map_smul_of_tower, δ_embed]

def differential (n : ℕ) : term ε n →ₗ[A] term ε (n+1) :=
  ((δ ε).comp (term ε n).subtype).codRestrict _ fun x => δ_mem ε x.property

@[simp] theorem differential_val (n : ℕ) (x : term ε n) :
    (differential ε n x).val = δ ε x.val := rfl

@[simp] theorem differential_start (c : Ground ε) : differential ε 0 (start ε c) = 0 := by
  apply Subtype.ext
  rw [differential_val, start_val, LinearMap.map_smul_of_tower, δ_η, smul_zero]
  rfl

variable [CharP K 2]

@[simp] theorem differential_sq (n : ℕ) (x : term ε n) :
    differential ε (n+1) (differential ε n x) = 0 := Subtype.ext (δ_sq ε x.val)

theorem exact_first : LinearMap.range (start ε) = LinearMap.ker (differential ε 0) := by
  apply le_antisymm
  · rintro _ ⟨c, rfl⟩
    exact differential_start ε c
  · intro x hx
    have hz : δ ε x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have he := contraction ε x.val
    rw [hz, map_zero, contract_zero ε x.property, map_zero, add_zero] at he
    exact ⟨(x.val 1 [] : K), Subtype.ext (sub_eq_zero.mp he.symm).symm⟩

theorem exact_next (n : ℕ) :
    LinearMap.range (differential ε n) = LinearMap.ker (differential ε (n+1)) := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    exact differential_sq ε n x
  · intro x hx
    have hz : δ ε x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    have hc : x.val 1 [] = 0 :=
      mem_piece.mp ((mem_term ε).mp x.property 1) [] (by simp)
    have he := contraction ε x.val
    rw [hz, map_zero, zero_add, hc, zero_smul, sub_zero] at he
    exact ⟨⟨contract ε x.val, contract_mem ε x.property⟩, Subtype.ext he⟩

/-- Injectivity and exactness including the augmentation. -/
theorem is_resolution :
    Function.Injective (start ε) ∧
    (∀ n, IsInjectiveModule A (term ε n)) ∧
    LinearMap.range (start ε) = LinearMap.ker (differential ε 0) ∧
    ∀ n, LinearMap.range (differential ε n) = LinearMap.ker (differential ε (n+1)) :=
  ⟨start_injective ε, term_injective ε, exact_first ε, exact_next ε⟩

end
end CharTwo.Bar.Resolution
