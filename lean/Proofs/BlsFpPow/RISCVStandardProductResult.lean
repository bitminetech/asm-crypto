import Proofs.BlsFpPow.RISCVStandardLinked
import Proofs.BlsFpMul.RISCVStandardFrame

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpMul.RISCV64 (readLimbs writeLimbs)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult resultRegion leftRegion rightRegion)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.Poly1305.RISCV64 (Replay)
open Crypto.Kzg.FrMul.RISCV64 (stackRegion savedStack savedMemory save_outside saveRegs)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside writeWords_word)
open Crypto.BlsFpNeg.ARM64 (nthWord)

theorem result_preserves {before out : CPU} {answer : Words}
    (result : SerialResult before out answer) (shape : Crypto.BlsFpMul.RISCV64.StandardCall.Footprints before)
    (p : Addr) (scratch : ¬(stackRegion before).Contains p) (dest : ¬(resultRegion before).Contains p) :
    out.mem.cells p = before.mem.cells p := by
  rw [result.memory, writeLimbs]
  exact (writeWords_outside _ _ _ _ _ (caller_outside_delta _ shape.result p dest)).trans
    (save_outside before shape.stack p scratch)

theorem result_words {before out : CPU} {answer : Words} (res : SerialResult before out answer) :
    readLimbs out.mem (resultRegion before).base = answer := by
  have lane (i : Fin 6) : out.mem.read64 ((resultRegion before).base + BitVec.ofNat 64 (8 * i.val)) =
      nthWord answer i.val := by
    rw [res.memory, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := lane 0
  have b := lane 1
  have c := lane 2
  have d := lane 3
  have e := lane 4
  have f := lane 5
  generalize answer = words at a b c d e f ⊢
  cases words
  simp [readLimbs, nthWord] at a b c d e f ⊢
  exact ⟨a, b, c, d, e, f⟩

theorem result_right_left {before out : CPU} {answer : Words}
    (res : SerialResult before out answer) (shape : Crypto.BlsFpMul.RISCV64.StandardCall.Footprints before) :
    answer.value = Crypto.BlsFpMul.referenceValue (readLimbs before.mem (leftRegion before).base).value
      (readLimbs before.mem (rightRegion before).base).value := by
  have left := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside before shape.stack (leftRegion before) shape.left shape.leftSeparate
    (by change 48 ≤ 48; decide)
  have right := Crypto.BlsFpMul.RISCV64.StandardCall.load_limbs_outside before shape.stack (rightRegion before) shape.right shape.rightSeparate
    (by change 48 ≤ 48; decide)
  have computes := res.refer
  change answer.value = Crypto.BlsFpMul.referenceValue (readLimbs (savedMemory before) (leftRegion before).base).value
    (readLimbs (savedMemory before) (rightRegion before).base).value at computes
  rw [left, right] at computes
  exact computes

theorem result_saved {before out : CPU} {answer : Words}
    (res : SerialResult before out answer) (shape : Crypto.BlsFpMul.RISCV64.StandardCall.Footprints before) (r : Reg)
    (member : r ∈ saveRegs) : out.reg r = before.reg r := by
  have ids : saveRegs.zipIdx.map Prod.fst = saveRegs := by decide +kernel
  rw [← ids] at member
  obtain ⟨which, occurs, rfl⟩ := List.mem_map.mp member
  exact Crypto.BlsFpMul.RISCV64.StandardCall.restore_saved before out answer shape res which occurs

end Crypto.BlsFpPow.RISCV64.Standard
