import Proofs.BlsFpSqrt.RISCVStandardSquareView

namespace Crypto.BlsFpSqrt.RISCV64.Standard
set_option maxRecDepth 16000
set_option maxHeartbeats 4500000
open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpSqrt.ARM64.Restricted (restrictMem restricted_read8 restricted_read64 restricted_exec)
open Crypto.BlsFpSqrt.RISCV64.ViewOps (view_mem)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (codeRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

private theorem image_frame {base : Addr} (c : Invocation base) (i : Image) :
    (frame c.cpu).Disjoint (imageArea base i) :=
  fun p h => c.separated p (.inr h.1) (.inl ⟨i, h.2⟩)

private theorem pool_frame {base : Addr} (c : Invocation base) :
    (frame c.cpu).Disjoint (poolArea base) :=
  fun p h => c.separated p (.inr h.1) (.inr (.inr (.inr (.inl h.2))))

theorem square_code {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    Crypto.Poly1305.RISCV64.loaded Crypto.BlsFpMul.Standard.riscvInstructions
      (calleeBase base 1) (narrowedSquare base s) := by
  intro j valid
  let a := calleeBase base 1 + BitVec.ofNat 64 j
  have inside : (imageArea base .multiply).Contains a :=
    caller_region_contains_offset (imageArea base .multiply) (c.imagePlacement .multiply).window.noWrap j
      (Nat.lt_of_lt_of_le valid (Nat.le_add_right _ _))
  have same := p.frame a (fun own => image_frame c .multiply a ⟨own, inside⟩)
  change UInt8.ofBitVec ((restrictMem (squareScope base s) (squareEntry base s).mem).read8 a) = _
  rw [restricted_read8, (square_entry p).mem, read8_of_cell a same]
  exact c.image .multiply j valid

theorem square_exec {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    (narrowedSquare base s).mem.canExec (calleeBase base 1) (codeRegion (calleeBase base 1)).bytes = true := by
  have held (j : Nat) (fits : j < byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) :
      (squareScope base s).protected (calleeBase base 1 + BitVec.ofNat 64 j) := by
    exact .inl (.inl (caller_region_contains_offset (codeRegion (calleeBase base 1)) (c.imagePlacement .multiply).window.noWrap j fits))
  change (restrictMem (squareScope base s) (squareEntry base s).mem).canExec _ _ = _
  change (restrictMem (squareScope base s) (squareEntry base s).mem).canExec _ (byteLength Crypto.BlsFpMul.Standard.riscvInstructions + 2) = _
  rw [restricted_exec held, (square_entry p).mem]
  change s.mem.allPerm (·.x) _ _ = true
  rw [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm p.permission (·.x)]
  exact (c.imagePlacement .multiply).executable

theorem square_constants {base : Addr} {c : Invocation base} {s : CPU} (p : Powered c s) :
    readLimbs (narrowedSquare base s).mem (poolArea base).base = Crypto.BlsFpNeg.modulusWords ∧
    (narrowedSquare base s).mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  have same : ReadSame s.mem c.cpu.mem (poolArea base) :=
    fun a hit => p.frame a (fun own => pool_frame c a ⟨own, hit⟩)
  constructor
  · change readLimbs (restrictMem (squareScope base s) (squareEntry base s).mem) _ = _
    rw [keeps_values, (square_entry p).mem, same.limbs c.pool.extent (by change 48 ≤ 56; decide)]
    exact c.poolMatch
  · change (restrictMem (squareScope base s) (squareEntry base s).mem).read64 _ = _
    rw [restricted_read64, (square_entry p).mem, same.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)]
    exact c.inverseMatch
end Crypto.BlsFpSqrt.RISCV64.Standard
