import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic

open Matrix
open scoped BigOperators MatrixOrder ComplexOrder

namespace Overlap

abbrev M (d : ℕ) := Matrix (Fin d) (Fin d) ℂ
abbrev Words (d n : ℕ) := Fin n → Fin d

def tensor (A : M d) (n : ℕ) : Matrix (Words d n) (Words d n) ℂ :=
  fun x y => ∏ i, A (x i) (y i)

theorem tensor_mul (A B : M d) (n : ℕ) : tensor (A*B) n = tensor A n*tensor B n := by
  classical
  ext x y
  change (∏ i, ∑ j, A (x i) j * B j (y i)) =
    ∑ z : Words d n, (∏ i, A (x i) (z i)) * (∏ i, B (z i) (y i))
  rw [Fintype.prod_sum]
  exact Finset.sum_congr rfl fun z _ => Finset.prod_mul_distrib

theorem tensor_one (d n : ℕ) : tensor (1:M d) n=1 := by
  classical
  ext x y
  by_cases heq : x=y
  · subst y; simp [tensor]
  · have hz : ∃ i,x i≠y i := by
      by_contra! hf
      exact heq (funext hf)
    obtain ⟨i,hi⟩ := hz
    rw [Matrix.one_apply_ne heq]
    unfold tensor
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

theorem tensor_star (A:M d) (n:ℕ) : tensor Aᴴ n=(tensor A n)ᴴ := by
  ext x y
  simp [tensor,Matrix.conjTranspose_apply,star_prod]

theorem tensor_psd (A:M d) (hA:A.PosSemidef) (n:ℕ) : (tensor A n).PosSemidef := by
  let B := CFC.sqrt A
  have hB : Bᴴ=B := (CFC.sqrt_nonneg A).posSemidef.isHermitian
  have hBB : B*Bᴴ=A := by rw [hB]; exact CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [←hBB,tensor_mul,tensor_star]
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem tensor_sqrt (A : M d) (hA:A.PosSemidef) (n:ℕ) :
    CFC.sqrt (tensor A n)=tensor (CFC.sqrt A) n := by
  apply (CFC.sqrt_eq_iff _ _ (tensor_psd A hA n).nonneg
    (tensor_psd _ (CFC.sqrt_nonneg A).posSemidef n).nonneg).2
  rw [←tensor_mul,CFC.sqrt_mul_sqrt_self A hA.nonneg]

theorem tensor_trace (A : M d) (n:ℕ) : (tensor A n).trace=A.trace^n := by
  classical
  change (∑ x:Words d n, ∏ i, A (x i) (x i)) = _
  rw [← (Fintype.prod_sum (f := fun (_ : Fin n) (j : Fin d) => A j j))]
  simp [Matrix.trace]

theorem mean_ge_identity {I : Type*} [Fintype I] [DecidableEq I]
    (X Y : Matrix I I ℂ) (hX:X.IsHermitian) (hY:Y.PosSemidef)
    (hXY:X*Y=1) (hYX:Y*X=1) :
    (1 : Matrix I I ℂ) ≤ (1/2:ℂ) • (X+Y) := by
  have hp := hY.mul_mul_conjTranspose_same (X-1)
  rw [Matrix.conjTranspose_sub,hX.eq,Matrix.conjTranspose_one] at hp
  have he : (X-1)*Y*(X-1)=X+Y-2 • (1 : Matrix I I ℂ) := by
    rw [Matrix.sub_mul,hXY,Matrix.one_mul,Matrix.sub_mul,Matrix.mul_sub,
      Matrix.mul_one,Matrix.mul_sub,hYX,Matrix.one_mul,Matrix.mul_one,two_smul]
    abel
  rw [he] at hp
  have hc : (0:ℂ) ≤ 1/2 := by rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div]; exact_mod_cast (by norm_num : (0:ℝ)≤1/2)
  have hh := hp.smul hc
  rw [← Matrix.nonneg_iff_posSemidef] at hh
  apply sub_nonneg.mp
  have he' : (1/2:ℂ) • (X+Y-2 • (1 : Matrix I I ℂ)) =
      (1/2:ℂ) • (X+Y)-1 := by
    rw [smul_sub]
    congr 1
    rw [two_smul,smul_add,← add_smul]
    norm_num
  rwa [he'] at hh


end Overlap
