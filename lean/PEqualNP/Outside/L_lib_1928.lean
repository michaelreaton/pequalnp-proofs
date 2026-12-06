import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1928

def injFinset : Finset (Fin 4 → Fin 5) :=
  (Finset.univ : Finset (Fin 4 → Fin 5)).filter Function.Injective

def injSum (u : Fin 4 → Fin 5 → ℂ) : ℂ :=
  ∑ f ∈ injFinset, ∏ i : Fin 4, u i (f i)

def permJ (W : Fin 4 → Fin 5 → ℂ) : ℂ :=
  ∑ f ∈ injFinset, ∏ i : Fin 4, (1 + W i (f i))

def P2 (W : Fin 4 → Fin 5 → ℂ) : ℂ :=
  3 * ∑ i : Fin 4, ∑ j : Fin 5, (W i j) ^ 2

noncomputable def P3 (W : Fin 4 → Fin 5 → ℂ) : ℂ :=
  (4 / 3 : ℂ) * ∑ i : Fin 4, ∑ j : Fin 5, (W i j) ^ 3

def P4 (W : Fin 4 → Fin 5 → ℂ) : ℂ :=
  (∑ j : Fin 5, W 0 j * W 1 j) * (∑ j : Fin 5, W 2 j * W 3 j) +
  (∑ j : Fin 5, W 0 j * W 2 j) * (∑ j : Fin 5, W 1 j * W 3 j) +
  (∑ j : Fin 5, W 0 j * W 3 j) * (∑ j : Fin 5, W 1 j * W 2 j) -
  6 * ∑ j : Fin 5, W 0 j * W 1 j * W 2 j * W 3 j

def P4u1 (U : Fin 4 → Fin 5 → ℂ) (z0 : Fin 5 → ℂ) : ℂ :=
  (∑ j : Fin 5, z0 j * U 1 j) * (∑ j : Fin 5, U 2 j * U 3 j) +
  (∑ j : Fin 5, z0 j * U 2 j) * (∑ j : Fin 5, U 1 j * U 3 j) +
  (∑ j : Fin 5, z0 j * U 3 j) * (∑ j : Fin 5, U 1 j * U 2 j) -
  6 * ∑ j : Fin 5, z0 j * U 1 j * U 2 j * U 3 j

def vecA (ω : ℂ) : Fin 4 → ℂ := ![0, 1, ω, ω ^ 2]

def vecB (ω : ℂ) : Fin 4 → ℂ := ![0, 1, ω ^ 2, ω]

def modeM (ζ : ℂ) (v : Fin 4 → ℂ) (k : ℕ) (i : Fin 4) (j : Fin 5) : ℂ :=
  v i * ζ ^ (k * j.val)

def familyM (ω ζ : ℂ) (A B C D : ℂ) (i : Fin 4) (j : Fin 5) : ℂ :=
  A * modeM ζ (vecA ω) 1 i j + B * modeM ζ (vecA ω) 4 i j +
  C * modeM ζ (vecB ω) 2 i j + D * modeM ζ (vecB ω) 3 i j

lemma omega_sq {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 2 = -ω - 1 := by
  linear_combination hω

lemma omega_cube {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * hω

lemma omega_pow4 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 4 = ω := by
  linear_combination (ω ^ 2 - ω) * hω

lemma omega_pow5 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 5 = -ω - 1 := by
  linear_combination (ω ^ 3 - ω ^ 2 + 1) * hω

lemma omega_pow6 {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) : ω ^ 6 = 1 := by
  linear_combination (ω ^ 4 - ω ^ 3 + ω - 1) * hω

lemma ab_sum_sq {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (f g : ℂ) :
    (∑ i : Fin 4, (vecA ω i * f + vecB ω i * g) ^ 2) = 6 * f * g := by
  rw [Fin.sum_univ_four]
  unfold vecA vecB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  simp only [omega_pow4 hω, omega_cube hω, omega_sq hω]
  ring

lemma ab_sum_cube {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (f g : ℂ) :
    (∑ i : Fin 4, (vecA ω i * f + vecB ω i * g) ^ 3) = 3 * f ^ 3 + 3 * g ^ 3 := by
  rw [Fin.sum_univ_four]
  unfold vecA vecB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  simp only [omega_pow6 hω, omega_pow5 hω, omega_pow4 hω, omega_cube hω]
  ring

lemma ab_sum_inner {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (f g α β : ℂ) :
    (∑ i : Fin 4, (vecA ω i * f + vecB ω i * g) * (vecA ω i * α + vecB ω i * β)) =
      3 * (f * β + g * α) := by
  rw [Fin.sum_univ_four]
  unfold vecA vecB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  simp only [omega_pow4 hω, omega_cube hω, omega_sq hω]
  ring

lemma ab_sum_triple {ω : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (f1 g1 f2 g2 α β : ℂ) :
    (∑ i : Fin 4, (vecA ω i * f1 + vecB ω i * g1) * (vecA ω i * f2 + vecB ω i * g2) *
      (vecA ω i * α + vecB ω i * β)) =
      3 * (f1 * f2 * α + g1 * g2 * β) := by
  rw [Fin.sum_univ_four]
  unfold vecA vecB
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring_nf
  simp only [omega_pow6 hω, omega_pow5 hω, omega_pow4 hω, omega_cube hω]
  ring

lemma sum_erase1 (j₀ : Fin 5) (g : Fin 5 → ℂ) :
    ∑ j ∈ (Finset.univ : Finset (Fin 5)).erase j₀, g j = (∑ j : Fin 5, g j) - g j₀ := by
  exact Finset.sum_erase_eq_sub (Finset.mem_univ j₀)

lemma sum_erase2 {j₀ j₁ : Fin 5} (h10 : j₁ ≠ j₀) (g : Fin 5 → ℂ) :
    ∑ j ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, g j =
      (∑ j : Fin 5, g j) - g j₀ - g j₁ := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_erase.mpr ⟨h10, Finset.mem_univ j₁⟩), sum_erase1]

lemma sum_erase3 {j₀ j₁ j₂ : Fin 5} (h10 : j₁ ≠ j₀) (h20 : j₂ ≠ j₀) (h21 : j₂ ≠ j₁)
    (g : Fin 5 → ℂ) :
    ∑ j ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, g j =
      (∑ j : Fin 5, g j) - g j₀ - g j₁ - g j₂ := by
  rw [Finset.sum_erase_eq_sub
    (Finset.mem_erase.mpr ⟨h21, Finset.mem_erase.mpr ⟨h20, Finset.mem_univ j₂⟩⟩),
    sum_erase2 h10]

lemma sum_mem_ite (s : Finset (Fin 5)) (g : Fin 5 → ℂ) :
    ∑ x ∈ s, g x = ∑ x : Fin 5, if x ∈ s then g x else 0 := by
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

lemma injSum_eq_nested (u : Fin 4 → Fin 5 → ℂ) :
    injSum u =
      ∑ j₀ : Fin 5, u 0 j₀ *
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, u 1 j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, u 2 j₂ *
            ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, u 3 j₃ := by
  let e : (Fin 4 → Fin 5) ≃ Fin 5 × Fin 5 × Fin 5 × Fin 5 :=
    { toFun := fun f => (f 0, f 1, f 2, f 3)
      invFun := fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2]
      left_inv := fun f => by ext i; fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  unfold injSum injFinset
  rw [Finset.sum_filter]
  have h1 :
      (∑ f : Fin 4 → Fin 5, if Function.Injective f then ∏ i : Fin 4, u i (f i) else 0) =
      ∑ p : Fin 5 × Fin 5 × Fin 5 × Fin 5,
        if Function.Injective ![p.1, p.2.1, p.2.2.1, p.2.2.2] then
          u 0 p.1 * u 1 p.2.1 * u 2 p.2.2.1 * u 3 p.2.2.2
        else 0 := by
    refine Fintype.sum_equiv e _ _ (fun f => ?_)
    have hf : ![f 0, f 1, f 2, f 3] = f := by
      ext i; fin_cases i <;> rfl
    simp only [e, Equiv.coe_fn_mk, hf, Fin.prod_univ_four]
  rw [h1]
  simp_rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun j₀ _ => ?_)
  conv_rhs => rw [sum_mem_ite, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j₁ _ => ?_)
  conv_rhs => rw [sum_mem_ite, Finset.mul_sum, mul_ite, mul_zero]
  have step1 :
      (if j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀ then
        u 0 j₀ * ∑ x : Fin 5, u 1 j₁ *
          if x ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁ then
            u 2 x * ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase x, u 3 j₃
          else 0
      else 0) =
      ∑ j₂ : Fin 5, ∑ j₃ : Fin 5,
        if Function.Injective ![j₀, j₁, j₂, j₃] then
          u 0 j₀ * u 1 j₁ * u 2 j₂ * u 3 j₃
        else 0 := by
    by_cases h10 : j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀
    · simp only [h10, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j₂ _ => ?_)
      by_cases h21 : j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁
      · simp only [h21, ↓reduceIte]
        conv_lhs => rw [sum_mem_ite, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j₃ _ => ?_)
        have hiff :
            (j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂) ↔
              Function.Injective ![j₀, j₁, j₂, j₃] := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at h10 h21 ⊢
          constructor
          · rintro ⟨h32, h31, h30⟩ a b hab
            fin_cases a <;> fin_cases b <;> simp_all [Ne.symm]
          · intro hinj
            refine ⟨?_, ?_, ?_⟩
            · intro h; exact absurd (hinj (show (![j₀, j₁, j₂, j₃] : Fin 4 → Fin 5) 3 = ![j₀, j₁, j₂, j₃] 2 from h)) (by decide)
            · intro h; exact absurd (hinj (show (![j₀, j₁, j₂, j₃] : Fin 4 → Fin 5) 3 = ![j₀, j₁, j₂, j₃] 1 from h)) (by decide)
            · intro h; exact absurd (hinj (show (![j₀, j₁, j₂, j₃] : Fin 4 → Fin 5) 3 = ![j₀, j₁, j₂, j₃] 0 from h)) (by decide)
        by_cases h3 : j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂
        · simp only [h3, hiff.mp h3, ↓reduceIte]; ring
        · have h3' : ¬ Function.Injective ![j₀, j₁, j₂, j₃] := fun h => h3 (hiff.mpr h)
          simp only [h3, h3', ↓reduceIte]; ring
      · simp only [h21, ↓reduceIte, mul_zero]
        symm
        refine Finset.sum_eq_zero (fun j₃ _ => ?_)
        have hninj : ¬ Function.Injective ![j₀, j₁, j₂, j₃] := by
          intro hinj
          apply h21
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at h10 ⊢
          refine ⟨?_, ?_⟩
          · intro h; exact absurd (hinj (show (![j₀, j₁, j₂, j₃] : Fin 4 → Fin 5) 2 = ![j₀, j₁, j₂, j₃] 1 from h)) (by decide)
          · intro h; exact absurd (hinj (show (![j₀, j₁, j₂, j₃] : Fin 4 → Fin 5) 2 = ![j₀, j₁, j₂, j₃] 0 from h)) (by decide)
        simp only [hninj, ↓reduceIte]
    · simp only [h10, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero (fun j₂ _ => Finset.sum_eq_zero (fun j₃ _ => ?_))
      have hninj : ¬ Function.Injective ![j₀, j₁, j₂, j₃] := by
        intro hinj
        apply h10
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro h
        exact absurd (hinj (show (![j₀, j₁, j₂, j₃] : Fin 4 → Fin 5) 1 = ![j₀, j₁, j₂, j₃] 0 from h)) (by decide)
      simp only [hninj, ↓reduceIte]
  exact step1.symm

lemma injSum_comp_equiv (σ : Equiv.Perm (Fin 4)) (u : Fin 4 → Fin 5 → ℂ) :
    injSum (fun i => u (σ i)) = injSum u := by
  unfold injSum injFinset
  let e : (Fin 4 → Fin 5) ≃ (Fin 4 → Fin 5) :=
    { toFun := fun f => f ∘ σ.symm
      invFun := fun f => f ∘ σ
      left_inv := fun f => by ext i; simp
      right_inv := fun f => by ext i; simp }
  refine Finset.sum_equiv e (fun f => ?_) (fun f _ => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_mk]
    constructor
    · intro hf; exact hf.comp σ.symm.injective
    · intro hf
      have : f = (f ∘ σ.symm) ∘ σ := by ext i; simp
      rw [this]
      exact hf.comp σ.injective
  · simp only [e, Equiv.coe_fn_mk]
    have h : (∏ i : Fin 4, u (σ i) (f i)) = ∏ i : Fin 4, u (σ i) (f (σ.symm (σ i))) :=
      Finset.prod_congr rfl (fun i _ => by simp)
    rw [h]
    exact Equiv.prod_comp σ (fun i => u i (f (σ.symm i)))

lemma sum_erase3_one {j₀ j₁ j₂ : Fin 5} (h10 : j₁ ≠ j₀) (h20 : j₂ ≠ j₀) (h21 : j₂ ≠ j₁) :
    ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = 2 := by
  rw [sum_erase3 h10 h20 h21]
  norm_num

lemma sum_erase2_const {j₀ j₁ : Fin 5} (h10 : j₁ ≠ j₀) (c : ℂ) :
    ∑ _j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, c = 3 * c := by
  rw [sum_erase2 h10]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma sum_erase1_const (j₀ : Fin 5) (c : ℂ) :
    ∑ _j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, c = 4 * c := by
  rw [sum_erase1]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma injSum_ones : injSum (fun _ _ => 1) = 120 := by
  rw [injSum_eq_nested]
  have s2 : ∀ (j₀ j₁ : Fin 5), j₁ ≠ j₀ →
      ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
        ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = 6 := by
    intro j₀ j₁ h10
    have hc :
        (∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ _j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (2 : ℂ) := by
      refine Finset.sum_congr rfl (fun j₂ hj₂ => ?_)
      have h21 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
      have h20 : j₂ ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
      rw [one_mul, sum_erase3_one h10 h20 h21]
    rw [hc, sum_erase2_const h10]
    norm_num
  have s1 : ∀ j₀ : Fin 5,
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (1 : ℂ) *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = 24 := by
    intro j₀
    have hc :
        (∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (1 : ℂ) *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
            ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ _j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (6 : ℂ) := by
      refine Finset.sum_congr rfl (fun j₁ hj₁ => ?_)
      rw [one_mul, s2 j₀ j₁ (Finset.mem_erase.mp hj₁).1]
    rw [hc, sum_erase1_const]
    norm_num
  have s0 :
      (∑ j₀ : Fin 5, (1 : ℂ) *
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (1 : ℂ) *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
            ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
      ∑ _j₀ : Fin 5, (24 : ℂ) := by
    refine Finset.sum_congr rfl (fun j₀ _ => ?_)
    rw [one_mul, s1 j₀]
  rw [s0]
  norm_num

lemma injSum_one_zero (v : Fin 5 → ℂ) (hv : ∑ j : Fin 5, v j = 0) :
    injSum ![v, fun _ => 1, fun _ => 1, fun _ => 1] = 0 := by
  rw [injSum_eq_nested]
  have s2 : ∀ (j₀ j₁ : Fin 5), j₁ ≠ j₀ →
      ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
        ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = 6 := by
    intro j₀ j₁ h10
    have hc :
        (∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ _j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (2 : ℂ) := by
      refine Finset.sum_congr rfl (fun j₂ hj₂ => ?_)
      have h21 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
      have h20 : j₂ ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
      rw [one_mul, sum_erase3_one h10 h20 h21]
    rw [hc, sum_erase2_const h10]
    norm_num
  have s1 : ∀ j₀ : Fin 5,
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (1 : ℂ) *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = 24 := by
    intro j₀
    have hc :
        (∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (1 : ℂ) *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
            ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ _j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (6 : ℂ) := by
      refine Finset.sum_congr rfl (fun j₁ hj₁ => ?_)
      rw [one_mul, s2 j₀ j₁ (Finset.mem_erase.mp hj₁).1]
    rw [hc, sum_erase1_const]
    norm_num
  have hcongr :
      (∑ j₀ : Fin 5, (![v, fun _ => 1, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 0 j₀ *
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (![v, fun _ => 1, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 1 j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (![v, fun _ => 1, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 2 j₂ *
            ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (![v, fun _ => 1, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 3 j₃) =
      ∑ j₀ : Fin 5, v j₀ * 24 := by
    refine Finset.sum_congr rfl (fun j₀ _ => ?_)
    change v j₀ *
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (1 : ℂ) *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = v j₀ * 24
    rw [s1 j₀]
  rw [hcongr, ← Finset.sum_mul, hv, zero_mul]

lemma injSum_two_zero (u v : Fin 5 → ℂ) (_hu : ∑ j : Fin 5, u j = 0) (hv : ∑ j : Fin 5, v j = 0) :
    injSum ![u, v, fun _ => 1, fun _ => 1] = -6 * ∑ j : Fin 5, u j * v j := by
  rw [injSum_eq_nested]
  have s2 : ∀ (j₀ j₁ : Fin 5), j₁ ≠ j₀ →
      ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
        ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = 6 := by
    intro j₀ j₁ h10
    have hc :
        (∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ _j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (2 : ℂ) := by
      refine Finset.sum_congr rfl (fun j₂ hj₂ => ?_)
      have h21 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
      have h20 : j₂ ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
      rw [one_mul, sum_erase3_one h10 h20 h21]
    rw [hc, sum_erase2_const h10]
    norm_num
  have hcongr :
      (∑ j₀ : Fin 5, (![u, v, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 0 j₀ *
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (![u, v, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 1 j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (![u, v, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 2 j₂ *
            ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (![u, v, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 3 j₃) =
      ∑ j₀ : Fin 5, -6 * (u j₀ * v j₀) := by
    refine Finset.sum_congr rfl (fun j₀ _ => ?_)
    change u j₀ *
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, v j₁ *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = -6 * (u j₀ * v j₀)
    have hc1 :
        (∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, v j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (1 : ℂ) *
            ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, v j₁ * 6 := by
      refine Finset.sum_congr rfl (fun j₁ hj₁ => ?_)
      rw [s2 j₀ j₁ (Finset.mem_erase.mp hj₁).1]
    rw [hc1, ← Finset.sum_mul, sum_erase1, hv]
    ring
  rw [hcongr, ← Finset.mul_sum]

lemma injSum_three_zero (u v w : Fin 5 → ℂ)
    (hu : ∑ j : Fin 5, u j = 0) (hv : ∑ j : Fin 5, v j = 0) (hw : ∑ j : Fin 5, w j = 0) :
    injSum ![u, v, w, fun _ => 1] = 4 * ∑ j : Fin 5, u j * v j * w j := by
  rw [injSum_eq_nested]
  have s2 : ∀ (j₀ j₁ : Fin 5), j₁ ≠ j₀ →
      ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, w j₂ *
        ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) =
      -2 * (w j₀ + w j₁) := by
    intro j₀ j₁ h10
    have hc :
        (∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, w j₂ *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, w j₂ * 2 := by
      refine Finset.sum_congr rfl (fun j₂ hj₂ => ?_)
      have h21 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
      have h20 : j₂ ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
      rw [sum_erase3_one h10 h20 h21]
    rw [hc, ← Finset.sum_mul, sum_erase2 h10, hw]
    ring
  have s1 : ∀ j₀ : Fin 5,
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, v j₁ *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, w j₂ *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) =
      4 * v j₀ * w j₀ - 2 * ∑ j₁ : Fin 5, v j₁ * w j₁ := by
    intro j₀
    have hc :
        (∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, v j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, w j₂ *
            ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ)) =
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (-2 * w j₀ * v j₁ + (-2) * (v j₁ * w j₁)) := by
      refine Finset.sum_congr rfl (fun j₁ hj₁ => ?_)
      rw [s2 j₀ j₁ (Finset.mem_erase.mp hj₁).1]
      ring
    rw [hc, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_erase1, sum_erase1, hv]
    ring
  have hcongr :
      (∑ j₀ : Fin 5, (![u, v, w, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 0 j₀ *
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (![u, v, w, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 1 j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (![u, v, w, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 2 j₂ *
            ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (![u, v, w, fun _ => 1] : Fin 4 → Fin 5 → ℂ) 3 j₃) =
      ∑ j₀ : Fin 5, (4 * (u j₀ * v j₀ * w j₀) - (2 * ∑ j₁ : Fin 5, v j₁ * w j₁) * u j₀) := by
    refine Finset.sum_congr rfl (fun j₀ _ => ?_)
    change u j₀ *
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, v j₁ *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, w j₂ *
          ∑ _j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (1 : ℂ) = _
    rw [s1 j₀]
    ring
  rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hu]
  ring

lemma injSum_four_zero (u₀ u₁ u₂ u₃ : Fin 5 → ℂ)
    (h0 : ∑ j : Fin 5, u₀ j = 0) (h1 : ∑ j : Fin 5, u₁ j = 0)
    (h2 : ∑ j : Fin 5, u₂ j = 0) (h3 : ∑ j : Fin 5, u₃ j = 0) :
    injSum ![u₀, u₁, u₂, u₃] =
      (∑ j : Fin 5, u₀ j * u₁ j) * (∑ j : Fin 5, u₂ j * u₃ j) +
      (∑ j : Fin 5, u₀ j * u₂ j) * (∑ j : Fin 5, u₁ j * u₃ j) +
      (∑ j : Fin 5, u₀ j * u₃ j) * (∑ j : Fin 5, u₁ j * u₂ j) -
      6 * ∑ j : Fin 5, u₀ j * u₁ j * u₂ j * u₃ j := by
  rw [injSum_eq_nested]
  have s2 : ∀ (j₀ j₁ : Fin 5), j₁ ≠ j₀ →
      ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, u₂ j₂ *
        ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, u₃ j₃ =
      2 * u₂ j₀ * u₃ j₀ + u₂ j₀ * u₃ j₁ + u₃ j₀ * u₂ j₁ + 2 * u₂ j₁ * u₃ j₁ -
        ∑ j₂ : Fin 5, u₂ j₂ * u₃ j₂ := by
    intro j₀ j₁ h10
    have hc :
        (∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, u₂ j₂ *
          ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, u₃ j₃) =
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁,
          (-(u₃ j₀ + u₃ j₁) * u₂ j₂ - u₂ j₂ * u₃ j₂) := by
      refine Finset.sum_congr rfl (fun j₂ hj₂ => ?_)
      have h21 : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂).1
      have h20 : j₂ ≠ j₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj₂).2).1
      rw [sum_erase3 h10 h20 h21, h3]
      ring
    rw [hc, Finset.sum_sub_distrib, ← Finset.mul_sum,
      sum_erase2 h10, sum_erase2 h10, h2]
    ring
  have s1 : ∀ j₀ : Fin 5,
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, u₁ j₁ *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, u₂ j₂ *
          ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, u₃ j₃ =
      u₁ j₀ * (∑ j : Fin 5, u₂ j * u₃ j) +
      u₂ j₀ * (∑ j : Fin 5, u₁ j * u₃ j) +
      u₃ j₀ * (∑ j : Fin 5, u₁ j * u₂ j) +
      2 * (∑ j : Fin 5, u₁ j * u₂ j * u₃ j) -
      6 * u₁ j₀ * u₂ j₀ * u₃ j₀ := by
    intro j₀
    have hc :
        (∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, u₁ j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, u₂ j₂ *
            ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, u₃ j₃) =
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀,
          ((2 * u₂ j₀ * u₃ j₀ - ∑ j : Fin 5, u₂ j * u₃ j) * u₁ j₁ +
           u₂ j₀ * (u₁ j₁ * u₃ j₁) +
           u₃ j₀ * (u₁ j₁ * u₂ j₁) +
           2 * (u₁ j₁ * u₂ j₁ * u₃ j₁)) := by
      refine Finset.sum_congr rfl (fun j₁ hj₁ => ?_)
      rw [s2 j₀ j₁ (Finset.mem_erase.mp hj₁).1]
      ring
    rw [hc, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_erase1, sum_erase1, sum_erase1, sum_erase1, h1]
    ring
  have hcongr :
      (∑ j₀ : Fin 5, (![u₀, u₁, u₂, u₃] : Fin 4 → Fin 5 → ℂ) 0 j₀ *
        ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, (![u₀, u₁, u₂, u₃] : Fin 4 → Fin 5 → ℂ) 1 j₁ *
          ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, (![u₀, u₁, u₂, u₃] : Fin 4 → Fin 5 → ℂ) 2 j₂ *
            ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, (![u₀, u₁, u₂, u₃] : Fin 4 → Fin 5 → ℂ) 3 j₃) =
      ∑ j₀ : Fin 5,
        ((u₀ j₀ * u₁ j₀) * (∑ j : Fin 5, u₂ j * u₃ j) +
         (u₀ j₀ * u₂ j₀) * (∑ j : Fin 5, u₁ j * u₃ j) +
         (u₀ j₀ * u₃ j₀) * (∑ j : Fin 5, u₁ j * u₂ j) +
         (2 * ∑ j : Fin 5, u₁ j * u₂ j * u₃ j) * u₀ j₀ -
         6 * (u₀ j₀ * u₁ j₀ * u₂ j₀ * u₃ j₀)) := by
    refine Finset.sum_congr rfl (fun j₀ _ => ?_)
    change u₀ j₀ *
      ∑ j₁ ∈ (Finset.univ : Finset (Fin 5)).erase j₀, u₁ j₁ *
        ∑ j₂ ∈ ((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁, u₂ j₂ *
          ∑ j₃ ∈ (((Finset.univ : Finset (Fin 5)).erase j₀).erase j₁).erase j₂, u₃ j₃ = _
    rw [s1 j₀]
    ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.mul_sum, h0]
  ring

lemma prod_comp_perm (σ : Equiv.Perm (Fin 4)) (g : Fin 4 → Fin 5 → ℂ) (f : Fin 4 → Fin 5) :
    (∏ i : Fin 4, g (σ i) (f i)) = ∏ i : Fin 4, g i (f (σ.symm i)) := by
  have h : (∏ i : Fin 4, g (σ i) (f i)) = ∏ i : Fin 4, g (σ i) (f (σ.symm (σ i))) :=
    Finset.prod_congr rfl (fun i _ => by simp)
  rw [h]
  exact Equiv.prod_comp σ (fun i => g i (f (σ.symm i)))

lemma injSum_one_zero_at (W : Fin 4 → Fin 5 → ℂ) (k : Fin 4) (hk : ∑ j : Fin 5, W k j = 0) :
    (∑ f ∈ injFinset, W k (f k)) = 0 := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 0 k
  have h1 :
      (∑ f ∈ injFinset, W k (f k)) =
      injSum (fun i => (![W k, fun _ => 1, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) (σ i)) := by
    unfold injSum
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [prod_comp_perm σ ![W k, fun _ => 1, fun _ => 1, fun _ => 1] f, Fin.prod_univ_four]
    have h0 : σ.symm 0 = k := by simp [σ]
    simp [h0]
  rw [h1, injSum_comp_equiv, injSum_one_zero (W k) hk]

lemma injSum_two_zero_at (W : Fin 4 → Fin 5 → ℂ) {r s : Fin 4} (hrs : r ≠ s)
    (hr : ∑ j : Fin 5, W r j = 0) (hs : ∑ j : Fin 5, W s j = 0) :
    (∑ f ∈ injFinset, W r (f r) * W s (f s)) = -6 * ∑ j : Fin 5, W r j * W s j := by
  have h1 : ∃ σ : Equiv.Perm (Fin 4), σ.symm 0 = r ∧ σ.symm 1 = s := by
    fin_cases r <;> fin_cases s <;> first
      | exact absurd rfl hrs
      | (refine ⟨Equiv.refl _, rfl, rfl⟩)
      | (refine ⟨Equiv.swap 0 1, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 1 2, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 1 3, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 2 * Equiv.swap 0 1, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 3 * Equiv.swap 0 1, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 2, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 2 * Equiv.swap 1 3, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 3, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 3 * Equiv.swap 1 2, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 1 * Equiv.swap 0 2, by decide, by decide⟩)
      | (refine ⟨Equiv.swap 0 1 * Equiv.swap 0 3, by decide, by decide⟩)
  rcases h1 with ⟨σ, hσ0, hσ1⟩
  have heq :
      (∑ f ∈ injFinset, W r (f r) * W s (f s)) =
      injSum (fun i => (![W r, W s, fun _ => 1, fun _ => 1] : Fin 4 → Fin 5 → ℂ) (σ i)) := by
    unfold injSum
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [prod_comp_perm σ ![W r, W s, fun _ => 1, fun _ => 1] f, Fin.prod_univ_four]
    simp [hσ0, hσ1]
  rw [heq, injSum_comp_equiv, injSum_two_zero (W r) (W s) hr hs]

lemma injSum_three_perm (W : Fin 4 → Fin 5 → ℂ) (a b c : Fin 4)
    (σ : Equiv.Perm (Fin 4)) (h0 : σ.symm 0 = a) (h1 : σ.symm 1 = b) (h2 : σ.symm 2 = c)
    (ha : ∑ j : Fin 5, W a j = 0) (hb : ∑ j : Fin 5, W b j = 0) (hc : ∑ j : Fin 5, W c j = 0) :
    (∑ f ∈ injFinset, W a (f a) * W b (f b) * W c (f c)) =
      4 * ∑ j : Fin 5, W a j * W b j * W c j := by
  have heq :
      (∑ f ∈ injFinset, W a (f a) * W b (f b) * W c (f c)) =
      injSum (fun i => (![W a, W b, W c, fun _ => 1] : Fin 4 → Fin 5 → ℂ) (σ i)) := by
    unfold injSum
    refine Finset.sum_congr rfl (fun f _ => ?_)
    rw [prod_comp_perm σ ![W a, W b, W c, fun _ => 1] f, Fin.prod_univ_four]
    simp [h0, h1, h2]
  rw [heq, injSum_comp_equiv, injSum_three_zero (W a) (W b) (W c) ha hb hc]

lemma permJ_eq_decomp (W : Fin 4 → Fin 5 → ℂ)
    (hrow : ∀ i : Fin 4, ∑ j : Fin 5, W i j = 0)
    (hcol : ∀ j : Fin 5, ∑ i : Fin 4, W i j = 0) :
    permJ W = 120 + P2 W + P3 W + P4 W := by
  unfold permJ
  have hexp : ∀ f : Fin 4 → Fin 5,
      (∏ i : Fin 4, (1 + W i (f i))) =
      1 +
      (W 0 (f 0) + W 1 (f 1) + W 2 (f 2) + W 3 (f 3)) +
      (W 0 (f 0) * W 1 (f 1) + W 0 (f 0) * W 2 (f 2) + W 0 (f 0) * W 3 (f 3) +
       W 1 (f 1) * W 2 (f 2) + W 1 (f 1) * W 3 (f 3) + W 2 (f 2) * W 3 (f 3)) +
      (W 1 (f 1) * W 2 (f 2) * W 3 (f 3) + W 0 (f 0) * W 2 (f 2) * W 3 (f 3) +
       W 0 (f 0) * W 1 (f 1) * W 3 (f 3) + W 0 (f 0) * W 1 (f 1) * W 2 (f 2)) +
      (W 0 (f 0) * W 1 (f 1) * W 2 (f 2) * W 3 (f 3)) := by
    intro f
    rw [Fin.prod_univ_four]
    ring
  simp_rw [hexp, Finset.sum_add_distrib]
  have h0 : (∑ _f ∈ injFinset, (1 : ℂ)) = 120 := by
    have := injSum_ones
    unfold injSum at this
    simpa using this
  have h10 := injSum_one_zero_at W 0 (hrow 0)
  have h11 := injSum_one_zero_at W 1 (hrow 1)
  have h12 := injSum_one_zero_at W 2 (hrow 2)
  have h13 := injSum_one_zero_at W 3 (hrow 3)
  have h201 := injSum_two_zero_at W (by decide : (0 : Fin 4) ≠ 1) (hrow 0) (hrow 1)
  have h202 := injSum_two_zero_at W (by decide : (0 : Fin 4) ≠ 2) (hrow 0) (hrow 2)
  have h203 := injSum_two_zero_at W (by decide : (0 : Fin 4) ≠ 3) (hrow 0) (hrow 3)
  have h212 := injSum_two_zero_at W (by decide : (1 : Fin 4) ≠ 2) (hrow 1) (hrow 2)
  have h213 := injSum_two_zero_at W (by decide : (1 : Fin 4) ≠ 3) (hrow 1) (hrow 3)
  have h223 := injSum_two_zero_at W (by decide : (2 : Fin 4) ≠ 3) (hrow 2) (hrow 3)
  have h30 := injSum_three_perm W 1 2 3 (Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1)
    (by decide) (by decide) (by decide) (hrow 1) (hrow 2) (hrow 3)
  have h31 := injSum_three_perm W 0 2 3 (Equiv.swap 2 3 * Equiv.swap 1 2)
    (by decide) (by decide) (by decide) (hrow 0) (hrow 2) (hrow 3)
  have h32 := injSum_three_perm W 0 1 3 (Equiv.swap 2 3)
    (by decide) (by decide) (by decide) (hrow 0) (hrow 1) (hrow 3)
  have h33 := injSum_three_perm W 0 1 2 (Equiv.refl _)
    rfl rfl rfl (hrow 0) (hrow 1) (hrow 2)
  have h4 : (∑ f ∈ injFinset, W 0 (f 0) * W 1 (f 1) * W 2 (f 2) * W 3 (f 3)) = P4 W := by
    have := injSum_four_zero (W 0) (W 1) (W 2) (W 3) (hrow 0) (hrow 1) (hrow 2) (hrow 3)
    unfold injSum at this
    unfold P4
    simpa [Fin.prod_univ_four, mul_assoc] using this
  rw [h0, h10, h11, h12, h13, h201, h202, h203, h212, h213, h223, h30, h31, h32, h33, h4]
  have hP2 :
      -6 * (∑ j : Fin 5, W 0 j * W 1 j) + -6 * (∑ j : Fin 5, W 0 j * W 2 j) +
      -6 * (∑ j : Fin 5, W 0 j * W 3 j) + -6 * (∑ j : Fin 5, W 1 j * W 2 j) +
      -6 * (∑ j : Fin 5, W 1 j * W 3 j) + -6 * (∑ j : Fin 5, W 2 j * W 3 j) = P2 W := by
    unfold P2
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hc := hcol j
    rw [Fin.sum_univ_four] at hc ⊢
    linear_combination -3 * (W 0 j + W 1 j + W 2 j + W 3 j) * hc
  have hP3 :
      4 * (∑ j : Fin 5, W 1 j * W 2 j * W 3 j) +
      4 * (∑ j : Fin 5, W 0 j * W 2 j * W 3 j) +
      4 * (∑ j : Fin 5, W 0 j * W 1 j * W 3 j) +
      4 * (∑ j : Fin 5, W 0 j * W 1 j * W 2 j) = P3 W := by
    unfold P3
    rw [Finset.sum_comm, Finset.mul_sum]
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have hc := hcol j
    rw [Fin.sum_univ_four] at hc ⊢
    have h3eq : W 3 j = -(W 0 j + W 1 j + W 2 j) := by
      linear_combination hc
    rw [h3eq]
    ring
  linear_combination hP2 + hP3

lemma zeta_sum_eq_zero {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) :
    1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hne : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by norm_num))
  have hmul : (ζ - 1) * (1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4) = 0 := by
    linear_combination h5
  exact (mul_eq_zero.mp hmul).resolve_left hne

lemma zeta_pow_mod {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (n : ℕ) :
    ζ ^ n = ζ ^ (n % 5) := by
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  conv_lhs => rw [← Nat.div_add_mod n 5]
  rw [pow_add, pow_mul, h5, one_pow, one_mul]

lemma zeta_pow_mul_congr {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) {a b : ℕ} (hab : a % 5 = b % 5) (m : ℕ) :
    ζ ^ (a * m) = ζ ^ (b * m) := by
  rw [zeta_pow_mod hζ (a * m), zeta_pow_mod hζ (b * m)]
  congr 1
  rw [Nat.mul_mod, hab, ← Nat.mul_mod]

lemma sum_zeta_pow {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (m : ℕ) :
    (∑ j : Fin 5, ζ ^ (m * j.val)) = if m % 5 = 0 then 5 else 0 := by
  have hz : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := zeta_sum_eq_zero hζ
  have hred : (∑ j : Fin 5, ζ ^ (m * j.val)) = ∑ j : Fin 5, ζ ^ ((m % 5) * j.val) := by
    refine Finset.sum_congr rfl (fun j _ => zeta_pow_mul_congr hζ (Nat.mod_mod m 5).symm j.val)
  rw [hred]
  have hm : m % 5 < 5 := Nat.mod_lt m (by norm_num)
  interval_cases h : m % 5
  · simp
  · simp [Fin.sum_univ_five]; linear_combination hz
  · simp [Fin.sum_univ_five]
    have h6 : ζ ^ 6 = ζ := by rw [zeta_pow_mod hζ 6]; norm_num
    have h8 : ζ ^ 8 = ζ ^ 3 := by rw [zeta_pow_mod hζ 8]
    linear_combination hz + h6 + h8
  · simp [Fin.sum_univ_five]
    have h6 : ζ ^ 6 = ζ := by rw [zeta_pow_mod hζ 6]; norm_num
    have h9 : ζ ^ 9 = ζ ^ 4 := by rw [zeta_pow_mod hζ 9]
    have h12 : ζ ^ 12 = ζ ^ 2 := by rw [zeta_pow_mod hζ 12]
    linear_combination hz + h6 + h9 + h12
  · simp [Fin.sum_univ_five]
    have h8 : ζ ^ 8 = ζ ^ 3 := by rw [zeta_pow_mod hζ 8]
    have h12 : ζ ^ 12 = ζ ^ 2 := by rw [zeta_pow_mod hζ 12]
    have h16 : ζ ^ 16 = ζ := by rw [zeta_pow_mod hζ 16]; norm_num
    linear_combination hz + h8 + h12 + h16

lemma fourier_inv_fin5 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (w : Fin 5 → ℂ)
    (hw : ∑ j : Fin 5, w j = 0) (j : Fin 5) :
    w j =
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (4 * r.val)) * ζ ^ (1 * j.val) +
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (3 * r.val)) * ζ ^ (2 * j.val) +
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (2 * r.val)) * ζ ^ (3 * j.val) +
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (1 * r.val)) * ζ ^ (4 * j.val) := by
  have h5 : ζ ^ 5 = 1 := hζ.pow_eq_one
  have hsum : ∀ r : Fin 5,
      ζ ^ (4 * r.val) * ζ ^ (1 * j.val) +
      ζ ^ (3 * r.val) * ζ ^ (2 * j.val) +
      ζ ^ (2 * r.val) * ζ ^ (3 * j.val) +
      ζ ^ (1 * r.val) * ζ ^ (4 * j.val) = if r = j then 4 else -1 := by
    intro r
    have hpow : ∀ k : ℕ, k ≤ 4 →
        ζ ^ ((5 - k) * r.val) * ζ ^ (k * j.val) = ζ ^ (k * (5 + j.val - r.val)) := by
      intro k hk
      rw [← pow_add, zeta_pow_mod hζ ((5 - k) * r.val + k * j.val),
        zeta_pow_mod hζ (k * (5 + j.val - r.val))]
      congr 1
      have hr : r.val < 5 := r.isLt
      have hrel : (5 - k) * r.val + k * j.val + 5 * k = k * (5 + j.val - r.val) + 5 * r.val := by
        zify [show k ≤ 5 by omega, show r.val ≤ 5 + j.val by omega]
        ring
      have hmod := congrArg (· % 5) hrel
      simpa [Nat.add_mul_mod_self_left] using hmod
    have h1 := hpow 1 (by norm_num)
    have h2 := hpow 2 (by norm_num)
    have h3 := hpow 3 (by norm_num)
    have h4 := hpow 4 (by norm_num)
    have e1 : ζ ^ (4 * r.val) * ζ ^ (1 * j.val) = ζ ^ (1 * (5 + j.val - r.val)) := by simpa using h1
    have e2 : ζ ^ (3 * r.val) * ζ ^ (2 * j.val) = ζ ^ (2 * (5 + j.val - r.val)) := by simpa using h2
    have e3 : ζ ^ (2 * r.val) * ζ ^ (3 * j.val) = ζ ^ (3 * (5 + j.val - r.val)) := by simpa using h3
    have e4 : ζ ^ (1 * r.val) * ζ ^ (4 * j.val) = ζ ^ (4 * (5 + j.val - r.val)) := by simpa using h4
    rw [e1, e2, e3, e4]
    by_cases hrj : r = j
    · subst hrj
      simp only [↓reduceIte]
      have hsub : 5 + r.val - r.val = 5 := by omega
      rw [hsub]
      have p1 : ζ ^ (1 * 5) = 1 := by simp [h5]
      have p2 : ζ ^ (2 * 5) = 1 := by rw [mul_comm, pow_mul, h5, one_pow]
      have p3 : ζ ^ (3 * 5) = 1 := by rw [mul_comm, pow_mul, h5, one_pow]
      have p4 : ζ ^ (4 * 5) = 1 := by rw [mul_comm, pow_mul, h5, one_pow]
      linear_combination p1 + p2 + p3 + p4
    · simp only [hrj, ↓reduceIte]
      set d := 5 + j.val - r.val
      have hd0 : d % 5 ≠ 0 := by
        intro hd
        apply hrj
        apply Fin.ext
        have hjlt := j.isLt
        have hrlt := r.isLt
        omega
      have htot := sum_zeta_pow hζ d
      simp only [hd0, ↓reduceIte, Fin.sum_univ_five] at htot
      have hd0' : ζ ^ (d * (0 : Fin 5).val) = 1 := by simp
      have hd1 : ζ ^ (1 * d) = ζ ^ (d * (1 : Fin 5).val) := by simp
      have hd2 : ζ ^ (2 * d) = ζ ^ (d * (2 : Fin 5).val) := by simp [mul_comm]
      have hd3 : ζ ^ (3 * d) = ζ ^ (d * (3 : Fin 5).val) := by simp [mul_comm]
      have hd4 : ζ ^ (4 * d) = ζ ^ (d * (4 : Fin 5).val) := by simp [mul_comm]
      rw [hd1, hd2, hd3, hd4]
      linear_combination htot - hd0'
  have hcomb :
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (4 * r.val)) * ζ ^ (1 * j.val) +
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (3 * r.val)) * ζ ^ (2 * j.val) +
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (2 * r.val)) * ζ ^ (3 * j.val) +
      ((1 / 5 : ℂ) * ∑ r : Fin 5, w r * ζ ^ (1 * r.val)) * ζ ^ (4 * j.val) =
      (1 / 5 : ℂ) * ∑ r : Fin 5, w r * (if r = j then (4 : ℂ) else -1) := by
    have hpt : ∀ r : Fin 5,
        (1 / 5 : ℂ) * (w r * (if r = j then (4 : ℂ) else -1)) =
        (1 / 5 : ℂ) * (w r * ζ ^ (4 * r.val)) * ζ ^ (1 * j.val) +
        (1 / 5 : ℂ) * (w r * ζ ^ (3 * r.val)) * ζ ^ (2 * j.val) +
        (1 / 5 : ℂ) * (w r * ζ ^ (2 * r.val)) * ζ ^ (3 * j.val) +
        (1 / 5 : ℂ) * (w r * ζ ^ (1 * r.val)) * ζ ^ (4 * j.val) := by
      intro r
      rw [← hsum r]
      ring
    conv_rhs => rw [Finset.mul_sum]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hcomb]
  have hsplit : (∑ r : Fin 5, w r * (if r = j then (4 : ℂ) else -1)) =
      5 * w j - ∑ r : Fin 5, w r := by
    have hpt : ∀ r : Fin 5, w r * (if r = j then (4 : ℂ) else -1) =
        (if r = j then 5 * w r else 0) - w r := by
      intro r
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']
    simp
  rw [hsplit, hw]
  ring

lemma familyM_eq_ab (ω ζ A B C D : ℂ) (i : Fin 4) (j : Fin 5) :
    familyM ω ζ A B C D i j =
      vecA ω i * (A * ζ ^ (1 * j.val) + B * ζ ^ (4 * j.val)) +
      vecB ω i * (C * ζ ^ (2 * j.val) + D * ζ ^ (3 * j.val)) := by
  unfold familyM modeM
  ring

lemma familyM_row_sum {ω ζ : ℂ} (hζ : IsPrimitiveRoot ζ 5) (A B C D : ℂ) (i : Fin 4) :
    ∑ j : Fin 5, familyM ω ζ A B C D i j = 0 := by
  simp_rw [familyM_eq_ab, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_zeta_pow hζ]
  norm_num

lemma familyM_col_sum {ω ζ : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (A B C D : ℂ) (j : Fin 5) :
    ∑ i : Fin 4, familyM ω ζ A B C D i j = 0 := by
  simp_rw [familyM_eq_ab, Fin.sum_univ_four, vecA, vecB]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (A * ζ ^ (1 * j.val) + B * ζ ^ (4 * j.val) +
    C * ζ ^ (2 * j.val) + D * ζ ^ (3 * j.val)) * hω

lemma familyM_P2 {ω ζ : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hζ : IsPrimitiveRoot ζ 5) (A B C D : ℂ) :
    P2 (familyM ω ζ A B C D) = 0 := by
  unfold P2
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin 5,
      (∑ i : Fin 4, (familyM ω ζ A B C D i j) ^ 2) =
      6 * (A * ζ ^ (1 * j.val) + B * ζ ^ (4 * j.val)) *
          (C * ζ ^ (2 * j.val) + D * ζ ^ (3 * j.val)) := by
    intro j
    simp_rw [familyM_eq_ab]
    exact ab_sum_sq hω _ _
  simp_rw [hinner]
  have hexp : ∀ j : Fin 5,
      6 * (A * ζ ^ (1 * j.val) + B * ζ ^ (4 * j.val)) *
          (C * ζ ^ (2 * j.val) + D * ζ ^ (3 * j.val)) =
      6 * A * C * ζ ^ (3 * j.val) + 6 * A * D * ζ ^ (4 * j.val) +
      6 * B * C * ζ ^ (6 * j.val) + 6 * B * D * ζ ^ (7 * j.val) := by
    intro j
    have p3 : ζ ^ (1 * j.val) * ζ ^ (2 * j.val) = ζ ^ (3 * j.val) := by rw [← pow_add]; congr 1; ring
    have p4 : ζ ^ (1 * j.val) * ζ ^ (3 * j.val) = ζ ^ (4 * j.val) := by rw [← pow_add]; congr 1; ring
    have p6 : ζ ^ (4 * j.val) * ζ ^ (2 * j.val) = ζ ^ (6 * j.val) := by rw [← pow_add]; congr 1; ring
    have p7 : ζ ^ (4 * j.val) * ζ ^ (3 * j.val) = ζ ^ (7 * j.val) := by rw [← pow_add]; congr 1; ring
    linear_combination 6 * A * C * p3 + 6 * A * D * p4 + 6 * B * C * p6 + 6 * B * D * p7
  simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zeta_pow hζ]
  norm_num

lemma familyM_P3 {ω ζ : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hζ : IsPrimitiveRoot ζ 5) (A B C D : ℂ) :
    P3 (familyM ω ζ A B C D) = 0 := by
  unfold P3
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin 5,
      (∑ i : Fin 4, (familyM ω ζ A B C D i j) ^ 3) =
      3 * (A * ζ ^ (1 * j.val) + B * ζ ^ (4 * j.val)) ^ 3 +
      3 * (C * ζ ^ (2 * j.val) + D * ζ ^ (3 * j.val)) ^ 3 := by
    intro j
    simp_rw [familyM_eq_ab]
    exact ab_sum_cube hω _ _
  simp_rw [hinner]
  have hf3 : ∀ j : Fin 5,
      (A * ζ ^ (1 * j.val) + B * ζ ^ (4 * j.val)) ^ 3 =
      A ^ 3 * ζ ^ (3 * j.val) + 3 * A ^ 2 * B * ζ ^ (6 * j.val) +
      3 * A * B ^ 2 * ζ ^ (9 * j.val) + B ^ 3 * ζ ^ (12 * j.val) := by
    intro j
    have p3 : (ζ ^ (1 * j.val)) ^ 3 = ζ ^ (3 * j.val) := by rw [← pow_mul]; congr 1; ring
    have p6 : (ζ ^ (1 * j.val)) ^ 2 * ζ ^ (4 * j.val) = ζ ^ (6 * j.val) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have p9 : ζ ^ (1 * j.val) * (ζ ^ (4 * j.val)) ^ 2 = ζ ^ (9 * j.val) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have p12 : (ζ ^ (4 * j.val)) ^ 3 = ζ ^ (12 * j.val) := by rw [← pow_mul]; congr 1; ring
    linear_combination A ^ 3 * p3 + 3 * A ^ 2 * B * p6 + 3 * A * B ^ 2 * p9 + B ^ 3 * p12
  have hg3 : ∀ j : Fin 5,
      (C * ζ ^ (2 * j.val) + D * ζ ^ (3 * j.val)) ^ 3 =
      C ^ 3 * ζ ^ (6 * j.val) + 3 * C ^ 2 * D * ζ ^ (7 * j.val) +
      3 * C * D ^ 2 * ζ ^ (8 * j.val) + D ^ 3 * ζ ^ (9 * j.val) := by
    intro j
    have p6 : (ζ ^ (2 * j.val)) ^ 3 = ζ ^ (6 * j.val) := by rw [← pow_mul]; congr 1; ring
    have p7 : (ζ ^ (2 * j.val)) ^ 2 * ζ ^ (3 * j.val) = ζ ^ (7 * j.val) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have p8 : ζ ^ (2 * j.val) * (ζ ^ (3 * j.val)) ^ 2 = ζ ^ (8 * j.val) := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have p9 : (ζ ^ (3 * j.val)) ^ 3 = ζ ^ (9 * j.val) := by rw [← pow_mul]; congr 1; ring
    linear_combination C ^ 3 * p6 + 3 * C ^ 2 * D * p7 + 3 * C * D ^ 2 * p8 + D ^ 3 * p9
  simp_rw [hf3, hg3, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zeta_pow hζ]
  norm_num

lemma familyM_P4 (ω ζ A B C D : ℂ) :
    P4 (familyM ω ζ A B C D) = 0 := by
  unfold P4
  have h0 : ∀ j : Fin 5, familyM ω ζ A B C D 0 j = 0 := by
    intro j
    rw [familyM_eq_ab]
    unfold vecA vecB
    simp
  simp [h0]

lemma familyM_permJ {ω ζ : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hζ : IsPrimitiveRoot ζ 5) (A B C D : ℂ) :
    permJ (familyM ω ζ A B C D) = 120 := by
  rw [permJ_eq_decomp _ (familyM_row_sum hζ A B C D) (familyM_col_sum hω A B C D),
    familyM_P2 hω hζ, familyM_P3 hω hζ, familyM_P4]
  ring

lemma P2_smul (c : ℂ) (W : Fin 4 → Fin 5 → ℂ) :
    P2 (fun i j => c * W i j) = c ^ 2 * P2 W := by
  unfold P2
  simp_rw [mul_pow, ← Finset.mul_sum]
  ring

lemma P3_smul (c : ℂ) (W : Fin 4 → Fin 5 → ℂ) :
    P3 (fun i j => c * W i j) = c ^ 3 * P3 W := by
  unfold P3
  simp_rw [mul_pow, ← Finset.mul_sum]
  ring

lemma P4_smul (c : ℂ) (W : Fin 4 → Fin 5 → ℂ) :
    P4 (fun i j => c * W i j) = c ^ 4 * P4 W := by
  unfold P4
  have h2 : ∀ a b : Fin 4,
      (∑ j : Fin 5, (c * W a j) * (c * W b j)) = c ^ 2 * ∑ j : Fin 5, W a j * W b j := by
    intro a b
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  have h4 :
      (∑ j : Fin 5, (c * W 0 j) * (c * W 1 j) * (c * W 2 j) * (c * W 3 j)) =
      c ^ 4 * ∑ j : Fin 5, W 0 j * W 1 j * W 2 j * W 3 j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => by ring)
  rw [h2, h2, h2, h2, h2, h2, h4]
  ring

lemma P4_add_u1 (U Z : Fin 4 → Fin 5 → ℂ) (hU0 : ∀ j : Fin 5, U 0 j = 0)
    (h1 : P4 (fun i j => U i j + 1 * Z i j) = 0)
    (hm1 : P4 (fun i j => U i j + (-1) * Z i j) = 0)
    (h2 : P4 (fun i j => U i j + 2 * Z i j) = 0)
    (hZ : P4 Z = 0) :
    P4u1 U (Z 0) = 0 := by
  have hexp : ∀ u : ℂ,
      P4 (fun i j => U i j + u * Z i j) =
      u * P4u1 U (Z 0) +
      u ^ 2 * (
        (∑ j : Fin 5, Z 0 j * Z 1 j) * (∑ j : Fin 5, U 2 j * U 3 j) +
        (∑ j : Fin 5, Z 0 j * U 1 j) * (∑ j : Fin 5, (U 2 j * Z 3 j + Z 2 j * U 3 j)) +
        (∑ j : Fin 5, Z 0 j * Z 2 j) * (∑ j : Fin 5, U 1 j * U 3 j) +
        (∑ j : Fin 5, Z 0 j * U 2 j) * (∑ j : Fin 5, (U 1 j * Z 3 j + Z 1 j * U 3 j)) +
        (∑ j : Fin 5, Z 0 j * Z 3 j) * (∑ j : Fin 5, U 1 j * U 2 j) +
        (∑ j : Fin 5, Z 0 j * U 3 j) * (∑ j : Fin 5, (U 1 j * Z 2 j + Z 1 j * U 2 j)) -
        6 * ∑ j : Fin 5, Z 0 j * (Z 1 j * U 2 j * U 3 j + U 1 j * Z 2 j * U 3 j + U 1 j * U 2 j * Z 3 j)) +
      u ^ 3 * (
        (∑ j : Fin 5, Z 0 j * Z 1 j) * (∑ j : Fin 5, (U 2 j * Z 3 j + Z 2 j * U 3 j)) +
        (∑ j : Fin 5, Z 0 j * U 1 j) * (∑ j : Fin 5, Z 2 j * Z 3 j) +
        (∑ j : Fin 5, Z 0 j * Z 2 j) * (∑ j : Fin 5, (U 1 j * Z 3 j + Z 1 j * U 3 j)) +
        (∑ j : Fin 5, Z 0 j * U 2 j) * (∑ j : Fin 5, Z 1 j * Z 3 j) +
        (∑ j : Fin 5, Z 0 j * Z 3 j) * (∑ j : Fin 5, (U 1 j * Z 2 j + Z 1 j * U 2 j)) +
        (∑ j : Fin 5, Z 0 j * U 3 j) * (∑ j : Fin 5, Z 1 j * Z 2 j) -
        6 * ∑ j : Fin 5, Z 0 j * (U 1 j * Z 2 j * Z 3 j + Z 1 j * U 2 j * Z 3 j + Z 1 j * Z 2 j * U 3 j)) +
      u ^ 4 * P4 Z := by
    intro u
    unfold P4 P4u1
    have r0 : ∀ a : Fin 4,
        (∑ j : Fin 5, (U 0 j + u * Z 0 j) * (U a j + u * Z a j)) =
        u * (∑ j : Fin 5, Z 0 j * U a j) + u ^ 2 * (∑ j : Fin 5, Z 0 j * Z a j) := by
      intro a
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by rw [hU0 j]; ring)
    have r2 : ∀ a b : Fin 4,
        (∑ j : Fin 5, (U a j + u * Z a j) * (U b j + u * Z b j)) =
        (∑ j : Fin 5, U a j * U b j) +
        u * (∑ j : Fin 5, (U a j * Z b j + Z a j * U b j)) +
        u ^ 2 * (∑ j : Fin 5, Z a j * Z b j) := by
      intro a b
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    have r4 :
        (∑ j : Fin 5, (U 0 j + u * Z 0 j) * (U 1 j + u * Z 1 j) *
          (U 2 j + u * Z 2 j) * (U 3 j + u * Z 3 j)) =
        u * (∑ j : Fin 5, Z 0 j * U 1 j * U 2 j * U 3 j) +
        u ^ 2 * (∑ j : Fin 5, Z 0 j * (Z 1 j * U 2 j * U 3 j + U 1 j * Z 2 j * U 3 j + U 1 j * U 2 j * Z 3 j)) +
        u ^ 3 * (∑ j : Fin 5, Z 0 j * (U 1 j * Z 2 j * Z 3 j + Z 1 j * U 2 j * Z 3 j + Z 1 j * Z 2 j * U 3 j)) +
        u ^ 4 * (∑ j : Fin 5, Z 0 j * Z 1 j * Z 2 j * Z 3 j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => by rw [hU0 j]; ring)
    rw [r0 1, r0 2, r0 3, r2 2 3, r2 1 3, r2 1 2, r4]
    ring
  have e1 := hexp 1
  have em1 := hexp (-1)
  have e2 := hexp 2
  rw [h1, hZ] at e1
  rw [hm1, hZ] at em1
  rw [h2, hZ] at e2
  linear_combination -e1 + (1 / 3 : ℂ) * em1 + (1 / 6 : ℂ) * e2

lemma P4u1_pencil_formula {ω ζ : ℂ} (hω : ω ^ 2 + ω + 1 = 0) (hζ : IsPrimitiveRoot ζ 5)
    (z0 : Fin 5 → ℂ) (s t : ℂ) :
    P4u1 (familyM ω ζ s t (s + t) (s - t)) z0 =
      (30 * s ^ 2 * t - 6 * (3 * s ^ 2 * t + (s + t) ^ 3)) * (∑ j : Fin 5, z0 j * ζ ^ (1 * j.val)) +
      (30 * (s ^ 2 - t ^ 2) * (s + t) - 6 * (t ^ 3 + 3 * (s + t) ^ 2 * (s - t))) *
        (∑ j : Fin 5, z0 j * ζ ^ (2 * j.val)) +
      (30 * (s ^ 2 - t ^ 2) * (s - t) - 6 * (s ^ 3 + 3 * (s + t) * (s - t) ^ 2)) *
        (∑ j : Fin 5, z0 j * ζ ^ (3 * j.val)) +
      (30 * s * t ^ 2 - 6 * (3 * s * t ^ 2 + (s - t) ^ 3)) * (∑ j : Fin 5, z0 j * ζ ^ (4 * j.val)) := by
  let f : Fin 5 → ℂ := fun j => s * ζ ^ (1 * j.val) + t * ζ ^ (4 * j.val)
  let g : Fin 5 → ℂ := fun j => (s + t) * ζ ^ (2 * j.val) + (s - t) * ζ ^ (3 * j.val)
  have hU1 : ∀ j : Fin 5, familyM ω ζ s t (s + t) (s - t) 1 j = f j + g j := by
    intro j; rw [familyM_eq_ab]; simp [vecA, vecB, f, g]
  have hU2 : ∀ j : Fin 5, familyM ω ζ s t (s + t) (s - t) 2 j = ω * f j + ω ^ 2 * g j := by
    intro j; rw [familyM_eq_ab]; simp [vecA, vecB, f, g]
  have hU3 : ∀ j : Fin 5, familyM ω ζ s t (s + t) (s - t) 3 j = ω ^ 2 * f j + ω * g j := by
    intro j; rw [familyM_eq_ab]; simp [vecA, vecB, f, g]
  have hff : (∑ j : Fin 5, f j ^ 2) = 10 * s * t := by
    have hexp : ∀ j : Fin 5,
        f j ^ 2 = s ^ 2 * ζ ^ (2 * j.val) + 2 * s * t * ζ ^ (5 * j.val) + t ^ 2 * ζ ^ (8 * j.val) := by
      intro j
      dsimp only [f]
      have p2 : (ζ ^ (1 * j.val)) ^ 2 = ζ ^ (2 * j.val) := by rw [← pow_mul]; congr 1; ring
      have p5 : ζ ^ (1 * j.val) * ζ ^ (4 * j.val) = ζ ^ (5 * j.val) := by rw [← pow_add]; congr 1; ring
      have p8 : (ζ ^ (4 * j.val)) ^ 2 = ζ ^ (8 * j.val) := by rw [← pow_mul]; congr 1; ring
      linear_combination s ^ 2 * p2 + 2 * s * t * p5 + t ^ 2 * p8
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zeta_pow hζ]
    norm_num
    ring
  have hgg : (∑ j : Fin 5, g j ^ 2) = 10 * (s ^ 2 - t ^ 2) := by
    have hexp : ∀ j : Fin 5,
        g j ^ 2 = (s + t) ^ 2 * ζ ^ (4 * j.val) + 2 * (s + t) * (s - t) * ζ ^ (5 * j.val) +
          (s - t) ^ 2 * ζ ^ (6 * j.val) := by
      intro j
      dsimp only [g]
      have p4 : (ζ ^ (2 * j.val)) ^ 2 = ζ ^ (4 * j.val) := by rw [← pow_mul]; congr 1; ring
      have p5 : ζ ^ (2 * j.val) * ζ ^ (3 * j.val) = ζ ^ (5 * j.val) := by rw [← pow_add]; congr 1; ring
      have p6 : (ζ ^ (3 * j.val)) ^ 2 = ζ ^ (6 * j.val) := by rw [← pow_mul]; congr 1; ring
      linear_combination (s + t) ^ 2 * p4 + 2 * (s + t) * (s - t) * p5 + (s - t) ^ 2 * p6
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zeta_pow hζ]
    norm_num
    ring
  have hfg : (∑ j : Fin 5, f j * g j) = 0 := by
    have hexp : ∀ j : Fin 5,
        f j * g j = s * (s + t) * ζ ^ (3 * j.val) + s * (s - t) * ζ ^ (4 * j.val) +
          t * (s + t) * ζ ^ (6 * j.val) + t * (s - t) * ζ ^ (7 * j.val) := by
      intro j
      dsimp only [f, g]
      have p3 : ζ ^ (1 * j.val) * ζ ^ (2 * j.val) = ζ ^ (3 * j.val) := by rw [← pow_add]; congr 1; ring
      have p4 : ζ ^ (1 * j.val) * ζ ^ (3 * j.val) = ζ ^ (4 * j.val) := by rw [← pow_add]; congr 1; ring
      have p6 : ζ ^ (4 * j.val) * ζ ^ (2 * j.val) = ζ ^ (6 * j.val) := by rw [← pow_add]; congr 1; ring
      have p7 : ζ ^ (4 * j.val) * ζ ^ (3 * j.val) = ζ ^ (7 * j.val) := by rw [← pow_add]; congr 1; ring
      linear_combination s * (s + t) * p3 + s * (s - t) * p4 + t * (s + t) * p6 + t * (s - t) * p7
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, sum_zeta_pow hζ]
    norm_num
  have h23 : (∑ j : Fin 5, familyM ω ζ s t (s + t) (s - t) 2 j *
      familyM ω ζ s t (s + t) (s - t) 3 j) = 10 * (s * t + s ^ 2 - t ^ 2) := by
    have hpt : ∀ j : Fin 5,
        familyM ω ζ s t (s + t) (s - t) 2 j * familyM ω ζ s t (s + t) (s - t) 3 j =
        f j ^ 2 - f j * g j + g j ^ 2 := by
      intro j
      rw [hU2 j, hU3 j]
      ring_nf
      simp only [omega_pow4 hω, omega_cube hω, omega_sq hω]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, hff, hgg, hfg]
    ring
  have h13 : (∑ j : Fin 5, familyM ω ζ s t (s + t) (s - t) 1 j *
      familyM ω ζ s t (s + t) (s - t) 3 j) = 10 * (ω ^ 2 * s * t + ω * (s ^ 2 - t ^ 2)) := by
    have hpt : ∀ j : Fin 5,
        familyM ω ζ s t (s + t) (s - t) 1 j * familyM ω ζ s t (s + t) (s - t) 3 j =
        ω ^ 2 * f j ^ 2 + (ω + ω ^ 2) * (f j * g j) + ω * g j ^ 2 := by
      intro j
      rw [hU1 j, hU3 j]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hff, hgg, hfg]
    ring
  have h12 : (∑ j : Fin 5, familyM ω ζ s t (s + t) (s - t) 1 j *
      familyM ω ζ s t (s + t) (s - t) 2 j) = 10 * (ω * s * t + ω ^ 2 * (s ^ 2 - t ^ 2)) := by
    have hpt : ∀ j : Fin 5,
        familyM ω ζ s t (s + t) (s - t) 1 j * familyM ω ζ s t (s + t) (s - t) 2 j =
        ω * f j ^ 2 + (ω + ω ^ 2) * (f j * g j) + ω ^ 2 * g j ^ 2 := by
      intro j
      rw [hU1 j, hU2 j]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, hff, hgg, hfg]
    ring
  have hprod3 : ∀ j : Fin 5,
      familyM ω ζ s t (s + t) (s - t) 1 j *
      familyM ω ζ s t (s + t) (s - t) 2 j *
      familyM ω ζ s t (s + t) (s - t) 3 j = f j ^ 3 + g j ^ 3 := by
    intro j
    rw [hU1 j, hU2 j, hU3 j]
    ring_nf
    simp only [omega_pow4 hω, omega_cube hω, omega_sq hω]
    ring
  have hstep1 :
      P4u1 (familyM ω ζ s t (s + t) (s - t)) z0 =
      30 * s * t * (∑ j : Fin 5, z0 j * f j) +
      30 * (s ^ 2 - t ^ 2) * (∑ j : Fin 5, z0 j * g j) -
      6 * (∑ j : Fin 5, z0 j * (f j ^ 3 + g j ^ 3)) := by
    unfold P4u1
    rw [h23, h13, h12]
    have ha1 : (∑ j : Fin 5, z0 j * familyM ω ζ s t (s + t) (s - t) 1 j) =
        (∑ j : Fin 5, z0 j * f j) + (∑ j : Fin 5, z0 j * g j) := by
      simp_rw [hU1, mul_add, Finset.sum_add_distrib]
    have ha2 : (∑ j : Fin 5, z0 j * familyM ω ζ s t (s + t) (s - t) 2 j) =
        ω * (∑ j : Fin 5, z0 j * f j) + ω ^ 2 * (∑ j : Fin 5, z0 j * g j) := by
      simp_rw [hU2, mul_add, Finset.sum_add_distrib]
      have p1 : (∑ j : Fin 5, z0 j * (ω * f j)) = ω * ∑ j : Fin 5, z0 j * f j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have p2 : (∑ j : Fin 5, z0 j * (ω ^ 2 * g j)) = ω ^ 2 * ∑ j : Fin 5, z0 j * g j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [p1, p2]
    have ha3 : (∑ j : Fin 5, z0 j * familyM ω ζ s t (s + t) (s - t) 3 j) =
        ω ^ 2 * (∑ j : Fin 5, z0 j * f j) + ω * (∑ j : Fin 5, z0 j * g j) := by
      simp_rw [hU3, mul_add, Finset.sum_add_distrib]
      have p1 : (∑ j : Fin 5, z0 j * (ω ^ 2 * f j)) = ω ^ 2 * ∑ j : Fin 5, z0 j * f j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      have p2 : (∑ j : Fin 5, z0 j * (ω * g j)) = ω * ∑ j : Fin 5, z0 j * g j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [p1, p2]
    have ha4 : (∑ j : Fin 5, z0 j * familyM ω ζ s t (s + t) (s - t) 1 j *
        familyM ω ζ s t (s + t) (s - t) 2 j * familyM ω ζ s t (s + t) (s - t) 3 j) =
        ∑ j : Fin 5, z0 j * (f j ^ 3 + g j ^ 3) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have := hprod3 j
      linear_combination z0 j * this
    rw [ha1, ha2, ha3, ha4]
    set Sf := ∑ j : Fin 5, z0 j * f j
    set Sg := ∑ j : Fin 5, z0 j * g j
    ring_nf
    simp only [omega_pow4 hω, omega_cube hω, omega_sq hω]
    ring
  rw [hstep1]
  have hSf : (∑ j : Fin 5, z0 j * f j) =
      s * (∑ j : Fin 5, z0 j * ζ ^ (1 * j.val)) + t * (∑ j : Fin 5, z0 j * ζ ^ (4 * j.val)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by dsimp only [f]; ring)
  have hSg : (∑ j : Fin 5, z0 j * g j) =
      (s + t) * (∑ j : Fin 5, z0 j * ζ ^ (2 * j.val)) +
      (s - t) * (∑ j : Fin 5, z0 j * ζ ^ (3 * j.val)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => by dsimp only [g]; ring)
  have hS3 : (∑ j : Fin 5, z0 j * (f j ^ 3 + g j ^ 3)) =
      (3 * s ^ 2 * t + (s + t) ^ 3) * (∑ j : Fin 5, z0 j * ζ ^ (1 * j.val)) +
      (t ^ 3 + 3 * (s + t) ^ 2 * (s - t)) * (∑ j : Fin 5, z0 j * ζ ^ (2 * j.val)) +
      (s ^ 3 + 3 * (s + t) * (s - t) ^ 2) * (∑ j : Fin 5, z0 j * ζ ^ (3 * j.val)) +
      (3 * s * t ^ 2 + (s - t) ^ 3) * (∑ j : Fin 5, z0 j * ζ ^ (4 * j.val)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    have h6 : ζ ^ (6 * j.val) = ζ ^ (1 * j.val) := zeta_pow_mul_congr hζ (by norm_num) j.val
    have h7 : ζ ^ (7 * j.val) = ζ ^ (2 * j.val) := zeta_pow_mul_congr hζ (by norm_num) j.val
    have h8 : ζ ^ (8 * j.val) = ζ ^ (3 * j.val) := zeta_pow_mul_congr hζ (by norm_num) j.val
    have h9 : ζ ^ (9 * j.val) = ζ ^ (4 * j.val) := zeta_pow_mul_congr hζ (by norm_num) j.val
    have h12 : ζ ^ (12 * j.val) = ζ ^ (2 * j.val) := zeta_pow_mul_congr hζ (by norm_num) j.val
    have p3 : (ζ ^ (1 * j.val)) ^ 3 = ζ ^ (3 * j.val) := by rw [← pow_mul]; congr 1; ring
    have p6a : (ζ ^ (1 * j.val)) ^ 2 * ζ ^ (4 * j.val) = ζ ^ (1 * j.val) := by
      rw [← pow_mul, ← pow_add, show 1 * j.val * 2 + 4 * j.val = 6 * j.val by ring]
      exact h6
    have p9a : ζ ^ (1 * j.val) * (ζ ^ (4 * j.val)) ^ 2 = ζ ^ (4 * j.val) := by
      rw [← pow_mul, ← pow_add, show 1 * j.val + 4 * j.val * 2 = 9 * j.val by ring]
      exact h9
    have p12a : (ζ ^ (4 * j.val)) ^ 3 = ζ ^ (2 * j.val) := by
      rw [← pow_mul, show 4 * j.val * 3 = 12 * j.val by ring]
      exact h12
    have p6b : (ζ ^ (2 * j.val)) ^ 3 = ζ ^ (1 * j.val) := by
      rw [← pow_mul, show 2 * j.val * 3 = 6 * j.val by ring]
      exact h6
    have p7b : (ζ ^ (2 * j.val)) ^ 2 * ζ ^ (3 * j.val) = ζ ^ (2 * j.val) := by
      rw [← pow_mul, ← pow_add, show 2 * j.val * 2 + 3 * j.val = 7 * j.val by ring]
      exact h7
    have p8b : ζ ^ (2 * j.val) * (ζ ^ (3 * j.val)) ^ 2 = ζ ^ (3 * j.val) := by
      rw [← pow_mul, ← pow_add, show 2 * j.val + 3 * j.val * 2 = 8 * j.val by ring]
      exact h8
    have p9b : (ζ ^ (3 * j.val)) ^ 3 = ζ ^ (4 * j.val) := by
      rw [← pow_mul, show 3 * j.val * 3 = 9 * j.val by ring]
      exact h9
    dsimp only [f, g]
    linear_combination
      z0 j * (s ^ 3 * p3 + 3 * s ^ 2 * t * p6a + 3 * s * t ^ 2 * p9a + t ^ 3 * p12a +
        (s + t) ^ 3 * p6b + 3 * (s + t) ^ 2 * (s - t) * p7b +
        3 * (s + t) * (s - t) ^ 2 * p8b + (s - t) ^ 3 * p9b)
  rw [hSf, hSg, hS3]
  ring

end PEqualNP.Outside.L_lib_1928

theorem PEqualNP.Outside.L_lib_1928 : (
  ∀ (ω ζ : ℂ), ω^2 + ω + 1 = 0 → IsPrimitiveRoot ζ 5 →
    let V := Fin 4 → Fin 5 → ℂ
    let a : Fin 4 → ℂ := ![0,1,ω,ω^2]
    let b : Fin 4 → ℂ := ![0,1,ω^2,ω]
    let mode := fun (v : Fin 4 → ℂ) (k : ℕ) (i : Fin 4) (j : Fin 5) =>
      v i * ζ^(k*j.val)
    let family := fun (A B C D : ℂ) (i : Fin 4) (j : Fin 5) =>
      A*mode a 1 i j + B*mode a 4 i j + C*mode b 2 i j + D*mode b 3 i j
    let X : V := family 1 0 1 1
    let Y : V := family 0 1 1 (-1)
    let level := fun (W : V) =>
      (∑ f ∈ (Finset.univ : Finset (Fin 4 → Fin 5)).filter Function.Injective,
        ∏ i : Fin 4, (1 + W i (f i))) = 120
    ∀ Z : V, (∀ i, ∑ j, Z i j = 0) → (∀ j, ∑ i, Z i j = 0) →
      ((∀ s t u : ℂ, level (fun i j => s*X i j + t*Y i j + u*Z i j)) ↔
        ∃ A B C D : ℂ, Z = family A B C D)
  ) := by
  intro ω ζ hω hζ V a b mode family X Y level Z hZrow hZcol
  have hfam_eq : ∀ A B C D : ℂ, family A B C D = PEqualNP.Outside.L_lib_1928.familyM ω ζ A B C D := by
    intro A B C D; rfl
  have hcomb_XY : ∀ s t : ℂ,
      (fun i j => s * X i j + t * Y i j) = PEqualNP.Outside.L_lib_1928.familyM ω ζ s t (s + t) (s - t) := by
    intro s t
    ext i j
    change s * PEqualNP.Outside.L_lib_1928.familyM ω ζ 1 0 1 1 i j +
      t * PEqualNP.Outside.L_lib_1928.familyM ω ζ 0 1 1 (-1) i j =
      PEqualNP.Outside.L_lib_1928.familyM ω ζ s t (s + t) (s - t) i j
    unfold PEqualNP.Outside.L_lib_1928.familyM
    ring
  constructor
  · intro hlevel
    have hhom : ∀ s t u : ℂ,
        PEqualNP.Outside.L_lib_1928.P2 (fun i j => s * X i j + t * Y i j + u * Z i j) = 0 ∧
        PEqualNP.Outside.L_lib_1928.P3 (fun i j => s * X i j + t * Y i j + u * Z i j) = 0 ∧
        PEqualNP.Outside.L_lib_1928.P4 (fun i j => s * X i j + t * Y i j + u * Z i j) = 0 := by
      intro s t u
      let W : V := fun i j => s * X i j + t * Y i j + u * Z i j
      have hWrow : ∀ i : Fin 4, ∑ j : Fin 5, W i j = 0 := by
        intro i
        have hX := PEqualNP.Outside.L_lib_1928.familyM_row_sum (ω := ω) hζ 1 0 1 1 i
        have hY := PEqualNP.Outside.L_lib_1928.familyM_row_sum (ω := ω) hζ 0 1 1 (-1) i
        have hZi := hZrow i
        simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum]
        change s * (∑ j : Fin 5, PEqualNP.Outside.L_lib_1928.familyM ω ζ 1 0 1 1 i j) +
          t * (∑ j : Fin 5, PEqualNP.Outside.L_lib_1928.familyM ω ζ 0 1 1 (-1) i j) +
          u * (∑ j : Fin 5, Z i j) = 0
        rw [hX, hY, hZi]
        ring
      have hWcol : ∀ j : Fin 5, ∑ i : Fin 4, W i j = 0 := by
        intro j
        have hX := PEqualNP.Outside.L_lib_1928.familyM_col_sum (ζ := ζ) hω 1 0 1 1 j
        have hY := PEqualNP.Outside.L_lib_1928.familyM_col_sum (ζ := ζ) hω 0 1 1 (-1) j
        have hZj := hZcol j
        simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum]
        change s * (∑ i : Fin 4, PEqualNP.Outside.L_lib_1928.familyM ω ζ 1 0 1 1 i j) +
          t * (∑ i : Fin 4, PEqualNP.Outside.L_lib_1928.familyM ω ζ 0 1 1 (-1) i j) +
          u * (∑ i : Fin 4, Z i j) = 0
        rw [hX, hY, hZj]
        ring
      have hlam : ∀ c : ℂ,
          c ^ 2 * PEqualNP.Outside.L_lib_1928.P2 W +
          c ^ 3 * PEqualNP.Outside.L_lib_1928.P3 W +
          c ^ 4 * PEqualNP.Outside.L_lib_1928.P4 W = 0 := by
        intro c
        have hc := hlevel (c * s) (c * t) (c * u)
        have hfun : (fun i j => (c * s) * X i j + (c * t) * Y i j + (c * u) * Z i j) =
            (fun i j => c * W i j) := by
          ext i j; simp only [W]; ring
        change PEqualNP.Outside.L_lib_1928.permJ (fun i j => (c * s) * X i j + (c * t) * Y i j + (c * u) * Z i j) = 120 at hc
        rw [hfun] at hc
        have hcrow : ∀ i : Fin 4, ∑ j : Fin 5, c * W i j = 0 := fun i => by
          rw [← Finset.mul_sum, hWrow i, mul_zero]
        have hccol : ∀ j : Fin 5, ∑ i : Fin 4, c * W i j = 0 := fun j => by
          rw [← Finset.mul_sum, hWcol j, mul_zero]
        rw [PEqualNP.Outside.L_lib_1928.permJ_eq_decomp _ hcrow hccol,
          PEqualNP.Outside.L_lib_1928.P2_smul,
          PEqualNP.Outside.L_lib_1928.P3_smul,
          PEqualNP.Outside.L_lib_1928.P4_smul] at hc
        linear_combination hc
      have e1 := hlam 1
      have em1 := hlam (-1)
      have e2 := hlam 2
      refine ⟨?_, ?_, ?_⟩
      · linear_combination e1 + (1 / 3 : ℂ) * em1 - (1 / 12 : ℂ) * e2
      · linear_combination (1 / 2 : ℂ) * e1 - (1 / 2 : ℂ) * em1
      · linear_combination (-1 / 2 : ℂ) * e1 + (1 / 6 : ℂ) * em1 + (1 / 12 : ℂ) * e2
    have hP4Z : PEqualNP.Outside.L_lib_1928.P4 Z = 0 := by
      have h := (hhom 0 0 1).2.2
      simpa using h
    have hP4u1_all : ∀ s t : ℂ,
        PEqualNP.Outside.L_lib_1928.P4u1 (PEqualNP.Outside.L_lib_1928.familyM ω ζ s t (s + t) (s - t)) (Z 0) = 0 := by
      intro s t
      have hU0 : ∀ j : Fin 5, PEqualNP.Outside.L_lib_1928.familyM ω ζ s t (s + t) (s - t) 0 j = 0 := by
        intro j
        rw [PEqualNP.Outside.L_lib_1928.familyM_eq_ab]
        unfold PEqualNP.Outside.L_lib_1928.vecA PEqualNP.Outside.L_lib_1928.vecB
        simp
      have h1 : PEqualNP.Outside.L_lib_1928.P4 (fun i j =>
          PEqualNP.Outside.L_lib_1928.familyM ω ζ s t (s + t) (s - t) i j + 1 * Z i j) = 0 := by
        have := (hhom s t 1).2.2
        rwa [← hcomb_XY s t]
      have hm1 : PEqualNP.Outside.L_lib_1928.P4 (fun i j =>
          PEqualNP.Outside.L_lib_1928.familyM ω ζ s t (s + t) (s - t) i j + (-1) * Z i j) = 0 := by
        have := (hhom s t (-1)).2.2
        rwa [← hcomb_XY s t]
      have h2 : PEqualNP.Outside.L_lib_1928.P4 (fun i j =>
          PEqualNP.Outside.L_lib_1928.familyM ω ζ s t (s + t) (s - t) i j + 2 * Z i j) = 0 := by
        have := (hhom s t 2).2.2
        rwa [← hcomb_XY s t]
      exact PEqualNP.Outside.L_lib_1928.P4_add_u1 _ Z hU0 h1 hm1 h2 hP4Z
    have hZ0 : ∀ j : Fin 5, Z 0 j = 0 := by
      have eq10 := hP4u1_all 1 0
      have eq01 := hP4u1_all 0 1
      have eq11 := hP4u1_all 1 1
      have eq1m1 := hP4u1_all 1 (-1)
      rw [PEqualNP.Outside.L_lib_1928.P4u1_pencil_formula hω hζ] at eq10 eq01 eq11 eq1m1
      set c1 := ∑ j : Fin 5, Z 0 j * ζ ^ (1 * j.val)
      set c2 := ∑ j : Fin 5, Z 0 j * ζ ^ (2 * j.val)
      set c3 := ∑ j : Fin 5, Z 0 j * ζ ^ (3 * j.val)
      set c4 := ∑ j : Fin 5, Z 0 j * ζ ^ (4 * j.val)
      have hc1 : c1 = 0 := by
        linear_combination (-1 / 60 : ℂ) * eq10 + (-1 / 180 : ℂ) * eq01 +
          (-1 / 45 : ℂ) * eq11 + (-1 / 180 : ℂ) * eq1m1
      have hc2 : c2 = 0 := by
        linear_combination (7 / 150 : ℂ) * eq10 + (-13 / 450 : ℂ) * eq01 +
          (1 / 900 : ℂ) * eq11 + (-11 / 900 : ℂ) * eq1m1
      have hc3 : c3 = 0 := by
        linear_combination (3 / 50 : ℂ) * eq10 + (19 / 450 : ℂ) * eq01 +
          (-13 / 900 : ℂ) * eq11 + (-7 / 900 : ℂ) * eq1m1
      have hc4 : c4 = 0 := by
        linear_combination (1 / 300 : ℂ) * eq10 + (-1 / 100 : ℂ) * eq01 +
          (1 / 100 : ℂ) * eq11 + (-2 / 75 : ℂ) * eq1m1
      intro j
      rw [PEqualNP.Outside.L_lib_1928.fourier_inv_fin5 hζ (Z 0) (hZrow 0) j]
      change ((1 / 5 : ℂ) * c4) * ζ ^ (1 * j.val) +
        ((1 / 5 : ℂ) * c3) * ζ ^ (2 * j.val) +
        ((1 / 5 : ℂ) * c2) * ζ ^ (3 * j.val) +
        ((1 / 5 : ℂ) * c1) * ζ ^ (4 * j.val) = 0
      rw [hc1, hc2, hc3, hc4]
      ring
    let α : Fin 5 → ℂ := fun j => (1 / 3 : ℂ) * (Z 1 j + ω ^ 2 * Z 2 j + ω * Z 3 j)
    let β : Fin 5 → ℂ := fun j => (1 / 3 : ℂ) * (Z 1 j + ω * Z 2 j + ω ^ 2 * Z 3 j)
    have hα_sum : ∑ j : Fin 5, α j = 0 := by
      simp only [α, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hZrow 1, hZrow 2, hZrow 3]
      ring
    have hβ_sum : ∑ j : Fin 5, β j = 0 := by
      simp only [β, ← Finset.mul_sum, Finset.sum_add_distrib]
      rw [hZrow 1, hZrow 2, hZrow 3]
      ring
    have hZ_ab : ∀ (i : Fin 4) (j : Fin 5),
        Z i j = PEqualNP.Outside.L_lib_1928.vecA ω i * α j + PEqualNP.Outside.L_lib_1928.vecB ω i * β j := by
      intro i j
      have hcj := hZcol j
      rw [Fin.sum_univ_four, hZ0 j] at hcj
      have h3eq : Z 3 j = -(Z 1 j + Z 2 j) := by linear_combination hcj
      fin_cases i
      · simp [PEqualNP.Outside.L_lib_1928.vecA, PEqualNP.Outside.L_lib_1928.vecB, hZ0 j]
      · change Z 1 j = 1 * α j + 1 * β j
        simp only [α, β, h3eq]
        ring_nf
        simp only [PEqualNP.Outside.L_lib_1928.omega_sq hω]
        ring
      · change Z 2 j = ω * α j + ω ^ 2 * β j
        simp only [α, β, h3eq]
        ring_nf
        simp only [PEqualNP.Outside.L_lib_1928.omega_pow4 hω,
          PEqualNP.Outside.L_lib_1928.omega_cube hω, PEqualNP.Outside.L_lib_1928.omega_sq hω]
        ring
      · change Z 3 j = ω ^ 2 * α j + ω * β j
        simp only [α, β, h3eq]
        ring_nf
        simp only [PEqualNP.Outside.L_lib_1928.omega_pow4 hω,
          PEqualNP.Outside.L_lib_1928.omega_cube hω, PEqualNP.Outside.L_lib_1928.omega_sq hω]
        ring
    have hP2_lin : ∀ s t : ℂ,
        ∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j) * Z i j = 0 := by
      intro s t
      have h1 := (hhom s t 1).1
      have h0 := (hhom s t 0).1
      have hz := (hhom 0 0 1).1
      unfold PEqualNP.Outside.L_lib_1928.P2 at h1 h0 hz
      have h1' :
          (∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j + 1 * Z i j) ^ 2) =
          (∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j + 0 * Z i j) ^ 2) +
          2 * (∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j) * Z i j) +
          (∑ i : Fin 4, ∑ j : Fin 5, (0 * X i j + 0 * Y i j + 1 * Z i j) ^ 2) := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      linear_combination (1 / 6 : ℂ) * h1 - (1 / 6 : ℂ) * h0 - (1 / 6 : ℂ) * hz - (1 / 2 : ℂ) * h1'
    have hP3_lin : ∀ s t : ℂ,
        ∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j) ^ 2 * Z i j = 0 := by
      intro s t
      have h1 := (hhom s t 1).2.1
      have hm1 := (hhom s t (-1)).2.1
      have hz := (hhom 0 0 1).2.1
      unfold PEqualNP.Outside.L_lib_1928.P3 at h1 hm1 hz
      have hdiff :
          (∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j + 1 * Z i j) ^ 3) -
          (∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j + (-1) * Z i j) ^ 3) =
          6 * (∑ i : Fin 4, ∑ j : Fin 5, (s * X i j + t * Y i j) ^ 2 * Z i j) +
          2 * (∑ i : Fin 4, ∑ j : Fin 5, (0 * X i j + 0 * Y i j + 1 * Z i j) ^ 3) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      linear_combination (1 / 8 : ℂ) * h1 - (1 / 8 : ℂ) * hm1 - (1 / 4 : ℂ) * hz - (1 / 6 : ℂ) * hdiff
    have hXZ : ∑ i : Fin 4, ∑ j : Fin 5, X i j * Z i j = 0 := by
      simpa using hP2_lin 1 0
    have hYZ : ∑ i : Fin 4, ∑ j : Fin 5, Y i j * Z i j = 0 := by
      simpa using hP2_lin 0 1
    have hY2Z : ∑ i : Fin 4, ∑ j : Fin 5, Y i j ^ 2 * Z i j = 0 := by
      simpa using hP3_lin 0 1
    have hXYZ : ∑ i : Fin 4, ∑ j : Fin 5, X i j * Y i j * Z i j = 0 := by
      have hp := hP3_lin 1 1
      have hm := hP3_lin 1 (-1)
      have hd :
          (∑ i : Fin 4, ∑ j : Fin 5, (1 * X i j + 1 * Y i j) ^ 2 * Z i j) -
          (∑ i : Fin 4, ∑ j : Fin 5, (1 * X i j + (-1) * Y i j) ^ 2 * Z i j) =
          4 * ∑ i : Fin 4, ∑ j : Fin 5, X i j * Y i j * Z i j := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by ring))
      linear_combination (1 / 4 : ℂ) * hp - (1 / 4 : ℂ) * hm - (1 / 4 : ℂ) * hd
    let A1 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, α j * ζ ^ (4 * j.val)
    let A2 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, α j * ζ ^ (3 * j.val)
    let A3 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, α j * ζ ^ (2 * j.val)
    let A4 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, α j * ζ ^ (1 * j.val)
    let B1 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, β j * ζ ^ (4 * j.val)
    let B2 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, β j * ζ ^ (3 * j.val)
    let B3 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, β j * ζ ^ (2 * j.val)
    let B4 : ℂ := (1 / 5 : ℂ) * ∑ j : Fin 5, β j * ζ ^ (1 * j.val)
    have hX_ab : ∀ i j, X i j =
        PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (1 * j.val)) +
        PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) := by
      intro i j
      change PEqualNP.Outside.L_lib_1928.familyM ω ζ 1 0 1 1 i j = _
      rw [PEqualNP.Outside.L_lib_1928.familyM_eq_ab]
      ring
    have hY_ab : ∀ i j, Y i j =
        PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (4 * j.val)) +
        PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) := by
      intro i j
      change PEqualNP.Outside.L_lib_1928.familyM ω ζ 0 1 1 (-1) i j = _
      rw [PEqualNP.Outside.L_lib_1928.familyM_eq_ab]
      ring
    have eqX : 15 * (B4 + A3 + A2) = 0 := by
      rw [Finset.sum_comm] at hXZ
      have hXZ' : (∑ j : Fin 5, 3 * (ζ ^ (1 * j.val) * β j + (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * α j)) = 0 := by
        rw [← hXZ]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        symm
        calc
          ∑ i : Fin 4, X i j * Z i j
              = ∑ i : Fin 4, (PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (1 * j.val)) +
                  PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) + ζ ^ (3 * j.val))) *
                  (PEqualNP.Outside.L_lib_1928.vecA ω i * α j + PEqualNP.Outside.L_lib_1928.vecB ω i * β j) :=
                Finset.sum_congr rfl (fun i _ => by rw [hX_ab i j, hZ_ab i j])
          _ = 3 * (ζ ^ (1 * j.val) * β j + (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * α j) :=
                PEqualNP.Outside.L_lib_1928.ab_sum_inner hω _ _ _ _
      have hev : (∑ j : Fin 5, 3 * (ζ ^ (1 * j.val) * β j + (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * α j)) =
          15 * (B4 + A3 + A2) := by
        simp only [B4, A3, A2]
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have p1 : (∑ j : Fin 5, ζ ^ (1 * j.val) * β j) = ∑ j : Fin 5, β j * ζ ^ (1 * j.val) :=
          Finset.sum_congr rfl (fun j _ => by ring)
        have p2 : (∑ j : Fin 5, (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * α j) =
            (∑ j : Fin 5, α j * ζ ^ (2 * j.val)) + (∑ j : Fin 5, α j * ζ ^ (3 * j.val)) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [p1, p2]
        ring
      linear_combination hXZ' - hev
    have eqY : 15 * (B1 + A3 - A2) = 0 := by
      rw [Finset.sum_comm] at hYZ
      have hYZ' : (∑ j : Fin 5, 3 * (ζ ^ (4 * j.val) * β j + (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * α j)) = 0 := by
        rw [← hYZ]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        symm
        calc
          ∑ i : Fin 4, Y i j * Z i j
              = ∑ i : Fin 4, (PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (4 * j.val)) +
                  PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val))) *
                  (PEqualNP.Outside.L_lib_1928.vecA ω i * α j + PEqualNP.Outside.L_lib_1928.vecB ω i * β j) :=
                Finset.sum_congr rfl (fun i _ => by rw [hY_ab i j, hZ_ab i j])
          _ = 3 * (ζ ^ (4 * j.val) * β j + (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * α j) :=
                PEqualNP.Outside.L_lib_1928.ab_sum_inner hω _ _ _ _
      have hev : (∑ j : Fin 5, 3 * (ζ ^ (4 * j.val) * β j + (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * α j)) =
          15 * (B1 + A3 - A2) := by
        simp only [B1, A3, A2]
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        have p1 : (∑ j : Fin 5, ζ ^ (4 * j.val) * β j) = ∑ j : Fin 5, β j * ζ ^ (4 * j.val) :=
          Finset.sum_congr rfl (fun j _ => by ring)
        have p2 : (∑ j : Fin 5, (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * α j) =
            (∑ j : Fin 5, α j * ζ ^ (2 * j.val)) - (∑ j : Fin 5, α j * ζ ^ (3 * j.val)) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun j _ => by ring)
        rw [p1, p2]
        ring
      linear_combination hYZ' - hev
    have eqY2 : 15 * (A2 + B1 + B4) = 0 := by
      rw [Finset.sum_comm] at hY2Z
      have hY2Z' : (∑ j : Fin 5, 3 * (ζ ^ (4 * j.val) * ζ ^ (4 * j.val) * α j +
          (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j)) = 0 := by
        rw [← hY2Z]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        symm
        calc
          ∑ i : Fin 4, Y i j ^ 2 * Z i j
              = ∑ i : Fin 4, (PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (4 * j.val)) +
                  PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val))) *
                  (PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (4 * j.val)) +
                  PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val))) *
                  (PEqualNP.Outside.L_lib_1928.vecA ω i * α j + PEqualNP.Outside.L_lib_1928.vecB ω i * β j) :=
                Finset.sum_congr rfl (fun i _ => by rw [sq, hY_ab i j, hZ_ab i j])
          _ = 3 * (ζ ^ (4 * j.val) * ζ ^ (4 * j.val) * α j +
                (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j) :=
                PEqualNP.Outside.L_lib_1928.ab_sum_triple hω _ _ _ _ _ _
      have hev : (∑ j : Fin 5, 3 * (ζ ^ (4 * j.val) * ζ ^ (4 * j.val) * α j +
          (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j)) =
          15 * (A2 + B1 + B4) := by
        simp only [A2, B1, B4]
        have hpt : ∀ j : Fin 5,
            3 * (ζ ^ (4 * j.val) * ζ ^ (4 * j.val) * α j +
              (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j) =
            3 * (α j * ζ ^ (3 * j.val)) + 3 * (β j * ζ ^ (4 * j.val)) +
            3 * (β j * ζ ^ (1 * j.val)) - 6 * β j := by
          intro j
          have p8 : ζ ^ (4 * j.val) * ζ ^ (4 * j.val) = ζ ^ (3 * j.val) := by
            rw [← pow_add, show 4 * j.val + 4 * j.val = 8 * j.val by ring]
            exact PEqualNP.Outside.L_lib_1928.zeta_pow_mul_congr hζ (by norm_num) j.val
          have p4 : ζ ^ (2 * j.val) * ζ ^ (2 * j.val) = ζ ^ (4 * j.val) := by
            rw [← pow_add]; congr 1; ring
          have p5 : ζ ^ (2 * j.val) * ζ ^ (3 * j.val) = 1 := by
            rw [← pow_add, show 2 * j.val + 3 * j.val = 5 * j.val by ring,
              pow_mul, hζ.pow_eq_one, one_pow]
          have p6 : ζ ^ (3 * j.val) * ζ ^ (3 * j.val) = ζ ^ (1 * j.val) := by
            rw [← pow_add, show 3 * j.val + 3 * j.val = 6 * j.val by ring]
            exact PEqualNP.Outside.L_lib_1928.zeta_pow_mul_congr hζ (by norm_num) j.val
          linear_combination 3 * α j * p8 + 3 * β j * p4 - 6 * β j * p5 + 3 * β j * p6
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hβ_sum]
        ring
      linear_combination hY2Z' - hev
    have eqXY : 15 * (B1 - B4) = 0 := by
      rw [Finset.sum_comm] at hXYZ
      have hXYZ' : (∑ j : Fin 5, 3 * (ζ ^ (1 * j.val) * ζ ^ (4 * j.val) * α j +
          (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j)) = 0 := by
        rw [← hXYZ]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        symm
        calc
          ∑ i : Fin 4, X i j * Y i j * Z i j
              = ∑ i : Fin 4, (PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (1 * j.val)) +
                  PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) + ζ ^ (3 * j.val))) *
                  (PEqualNP.Outside.L_lib_1928.vecA ω i * (ζ ^ (4 * j.val)) +
                  PEqualNP.Outside.L_lib_1928.vecB ω i * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val))) *
                  (PEqualNP.Outside.L_lib_1928.vecA ω i * α j + PEqualNP.Outside.L_lib_1928.vecB ω i * β j) :=
                Finset.sum_congr rfl (fun i _ => by rw [hX_ab i j, hY_ab i j, hZ_ab i j])
          _ = 3 * (ζ ^ (1 * j.val) * ζ ^ (4 * j.val) * α j +
                (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j) :=
                PEqualNP.Outside.L_lib_1928.ab_sum_triple hω _ _ _ _ _ _
      have hev : (∑ j : Fin 5, 3 * (ζ ^ (1 * j.val) * ζ ^ (4 * j.val) * α j +
          (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j)) =
          15 * (B1 - B4) := by
        simp only [B1, B4]
        have hpt : ∀ j : Fin 5,
            3 * (ζ ^ (1 * j.val) * ζ ^ (4 * j.val) * α j +
              (ζ ^ (2 * j.val) + ζ ^ (3 * j.val)) * (ζ ^ (2 * j.val) - ζ ^ (3 * j.val)) * β j) =
            3 * α j + 3 * (β j * ζ ^ (4 * j.val)) - 3 * (β j * ζ ^ (1 * j.val)) := by
          intro j
          have p5 : ζ ^ (1 * j.val) * ζ ^ (4 * j.val) = 1 := by
            rw [← pow_add, show 1 * j.val + 4 * j.val = 5 * j.val by ring,
              pow_mul, hζ.pow_eq_one, one_pow]
          have p4 : ζ ^ (2 * j.val) * ζ ^ (2 * j.val) = ζ ^ (4 * j.val) := by
            rw [← pow_add]; congr 1; ring
          have p6 : ζ ^ (3 * j.val) * ζ ^ (3 * j.val) = ζ ^ (1 * j.val) := by
            rw [← pow_add, show 3 * j.val + 3 * j.val = 6 * j.val by ring]
            exact PEqualNP.Outside.L_lib_1928.zeta_pow_mul_congr hζ (by norm_num) j.val
          linear_combination 3 * α j * p5 + 3 * β j * p4 - 3 * β j * p6
        simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hα_sum]
        ring
      linear_combination hXYZ' - hev
    have hA2 : A2 = 0 := by
      linear_combination (1 / 30 : ℂ) * eqX - (1 / 30 : ℂ) * eqY + (1 / 30 : ℂ) * eqXY
    have hB1 : B1 = 0 := by
      linear_combination (-1 / 60 : ℂ) * eqX + (1 / 60 : ℂ) * eqY + (1 / 30 : ℂ) * eqY2 + (1 / 60 : ℂ) * eqXY
    have hB4 : B4 = 0 := by
      linear_combination (-1 / 60 : ℂ) * eqX + (1 / 60 : ℂ) * eqY + (1 / 30 : ℂ) * eqY2 - (1 / 20 : ℂ) * eqXY
    have hA3 : A3 = 0 := by
      linear_combination (1 / 20 : ℂ) * eqX + (1 / 60 : ℂ) * eqY - (1 / 30 : ℂ) * eqY2 + (1 / 60 : ℂ) * eqXY
    refine ⟨A1, A4, B2, B3, ?_⟩
    rw [hfam_eq]
    ext i j
    rw [hZ_ab i j, PEqualNP.Outside.L_lib_1928.familyM_eq_ab]
    have hαj : α j = A1 * ζ ^ (1 * j.val) + A4 * ζ ^ (4 * j.val) := by
      have := PEqualNP.Outside.L_lib_1928.fourier_inv_fin5 hζ α hα_sum j
      change α j = A1 * ζ ^ (1 * j.val) + A2 * ζ ^ (2 * j.val) +
        A3 * ζ ^ (3 * j.val) + A4 * ζ ^ (4 * j.val) at this
      rw [this, hA2, hA3]
      ring
    have hβj : β j = B2 * ζ ^ (2 * j.val) + B3 * ζ ^ (3 * j.val) := by
      have := PEqualNP.Outside.L_lib_1928.fourier_inv_fin5 hζ β hβ_sum j
      change β j = B1 * ζ ^ (1 * j.val) + B2 * ζ ^ (2 * j.val) +
        B3 * ζ ^ (3 * j.val) + B4 * ζ ^ (4 * j.val) at this
      rw [this, hB1, hB4]
      ring
    rw [hαj, hβj]
  · rintro ⟨A, B, C, D, rfl⟩ s t u
    have hlin : (fun i j => s * X i j + t * Y i j + u * family A B C D i j) =
        PEqualNP.Outside.L_lib_1928.familyM ω ζ (s + u * A) (t + u * B) (s + t + u * C) (s - t + u * D) := by
      ext i j
      change s * PEqualNP.Outside.L_lib_1928.familyM ω ζ 1 0 1 1 i j +
        t * PEqualNP.Outside.L_lib_1928.familyM ω ζ 0 1 1 (-1) i j +
        u * PEqualNP.Outside.L_lib_1928.familyM ω ζ A B C D i j =
        PEqualNP.Outside.L_lib_1928.familyM ω ζ (s + u * A) (t + u * B) (s + t + u * C) (s - t + u * D) i j
      unfold PEqualNP.Outside.L_lib_1928.familyM
      ring
    change PEqualNP.Outside.L_lib_1928.permJ (fun i j => s * X i j + t * Y i j + u * family A B C D i j) = 120
    rw [hlin]
    exact PEqualNP.Outside.L_lib_1928.familyM_permJ hω hζ _ _ _ _
