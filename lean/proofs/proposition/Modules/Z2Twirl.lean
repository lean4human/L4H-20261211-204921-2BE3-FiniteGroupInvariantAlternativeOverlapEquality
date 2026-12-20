import Mathlib

open Matrix
open scoped BigOperators ComplexOrder MatrixOrder

namespace TwoBE3

abbrev G2 := Multiplicative (ZMod 2)
abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℂ

def other : G2 := Multiplicative.ofAdd 1

theorem other_ne_one : other ≠ 1 := by decide

theorem other_sq : other * other = 1 := by decide

theorem group_cases (g : G2) : g = 1 ∨ g = other := by
  let z := Multiplicative.toAdd g
  have hz : z = 0 ∨ z = 1 := by
    exact (show ∀ i : ZMod 2, i = 0 ∨ i = 1 by decide) z
  rcases hz with h|h
  · exact Or.inl (congrArg Multiplicative.ofAdd h)
  · exact Or.inr (congrArg Multiplicative.ofAdd h)

noncomputable def symUnitary {d : ℕ} (Z : Mat d) (hZ : Zᴴ = Z) (hZZ : Z*Z=1) :
    unitary (Mat d) :=
  ⟨Z, by change Zᴴ * Z = 1 ∧ Z * Zᴴ = 1; rw [hZ,hZZ]; exact ⟨rfl,rfl⟩⟩

noncomputable def representation {d : ℕ} (Z : Mat d) (hZ : Zᴴ = Z) (hZZ : Z*Z=1) :
    G2 →* unitary (Mat d) where
  toFun g := if g = 1 then 1 else symUnitary Z hZ hZZ
  map_one' := ite_eq_left rfl
  map_mul' g h := by
    rcases group_cases g with rfl|rfl
    · simp
    rcases group_cases h with rfl|rfl
    · simp
    rw [other_sq, ite_eq_left rfl, ite_eq_right other_ne_one]
    apply Subtype.ext
    exact hZZ.symm

@[simp] theorem representation_one {d : ℕ} (Z : Mat d) (hZ : Zᴴ=Z) (hZZ : Z*Z=1) :
    (representation Z hZ hZZ 1 : Mat d)=1 := by simp

@[simp] theorem representation_other {d : ℕ} (Z : Mat d) (hZ : Zᴴ=Z) (hZZ : Z*Z=1) :
    (representation Z hZ hZZ other : Mat d)=Z := by
  simp [representation, other_ne_one, symUnitary]

theorem group_sum {R : Type*} [AddCommMonoid R] (f : G2 → R) :
    ∑ g, f g = f 1 + f other := by
  have h : (Finset.univ : Finset G2) = {1,other} := by
    ext g
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact group_cases g
  rw [h, Finset.sum_insert (by simpa using other_ne_one.symm), Finset.sum_singleton]

def tensor {d : ℕ} (A : Mat d) (n : ℕ) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  fun x y => ∏ i, A (x i) (y i)

theorem tensor_mul {d : ℕ} (A B : Mat d) (n : ℕ) :
    tensor (A*B) n = tensor A n * tensor B n := by
  classical
  ext x y
  change (∏ i, ∑ j, A (x i) j * B j (y i)) =
    ∑ z : Fin n → Fin d, (∏ i, A (x i) (z i)) * (∏ i, B (z i) (y i))
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

theorem tensor_id (d n : ℕ) : tensor (1 : Mat d) n = 1 := by
  classical
  ext x y
  by_cases hxy : x=y
  · subst y; simp [tensor]
  · obtain ⟨i,hi⟩ : ∃ i,x i≠y i := by
      by_contra! hn
      exact hxy (funext hn)
    rw [Matrix.one_apply_ne hxy]
    unfold tensor
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensor_star {d : ℕ} (A : Mat d) (n : ℕ) : tensor Aᴴ n = (tensor A n)ᴴ := by
  ext x y
  simp [tensor, Matrix.conjTranspose_apply,star_prod]

noncomputable def twirl {d : ℕ} (u : G2 →* unitary (Mat d)) (A : Mat d) (n : ℕ) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  (Fintype.card G2 : ℂ)⁻¹ • ∑ g, tensor (u g : Mat d) n * tensor A n * (tensor (u g : Mat d) n)ᴴ

theorem twirl_representation {d : ℕ} (Z A : Mat d) (hZ : Zᴴ=Z) (hZZ : Z*Z=1) (n : ℕ) :
    twirl (representation Z hZ hZZ) A n = (1/2 : ℂ) • (tensor A n + tensor (Z*A*Z) n) := by
  unfold twirl
  rw [group_sum, representation_one, representation_other, tensor_id, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.mul_one, ← tensor_star, hZ]
  have hm (A B : Mat d) : tensor (A*B) n = tensor A n * tensor B n := tensor_mul A B n
  rw [← hm, ← hm]
  have hc : Fintype.card G2 = 2 := by decide
  rw [hc]
  norm_num

theorem invariant_of_conjugate {d : ℕ} (Z B : Mat d) (hZ : Zᴴ=Z) (hZZ : Z*Z=1) (hB : Z*B*Z=B) :
    ∀ g : G2, (representation Z hZ hZZ g : Mat d) * B *
      (representation Z hZ hZZ g : Mat d)ᴴ = B := by
  intro g
  rcases group_cases g with rfl|rfl
  · simp
  · simp [hZ,hB]


end TwoBE3
