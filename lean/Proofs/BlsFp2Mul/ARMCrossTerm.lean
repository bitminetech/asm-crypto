import Proofs.BlsFp2Mul.ARMPartition

namespace Crypto.BlsFp2Mul.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.Poly1305 (Word)
open Crypto.Kzg.FrMul (pack)
open Crypto.BlsFpNeg (modulus)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite)

structure CrossWritten (s t : Arm64.State) (value : Nat) where
  temporary : Nat → Word
  words : Nat → Word
  memory : t.mem = writeWords (writeWords s.mem (crossAddress s) temporary 6) (crossAddress s) words 12
  result : pack (readWords t.mem (crossAddress t) 12) = value
  stack : t.sp = s.sp
  status : t.status = s.status
  destination : t.readReg64 .x0 = s.readReg64 .x0
  link : t.readReg64 .lr = s.readReg64 .lr

attribute [local irreducible] runDecoded

set_option maxRecDepth 15000 in
set_option maxHeartbeats 13000000 in
theorem cross_term (s : Arm64.State) (align : s.sp &&& 15#64 = 0#64)
    (a : ReadWords s.mem (s.readReg64 .x26) 12) (b : ReadWords s.mem (s.readReg64 .x28) 12)
    (scratchRead : ReadWords s.mem (crossAddress s) 6) (scratchWrite : WriteWords s.mem (crossAddress s) 12)
    (a0 a1 b0 b1 : Nat)
    (ea0 : pack (readWords s.mem (s.readReg64 .x26) 6) = a0)
    (ea1 : pack (readWords s.mem (s.readReg64 .x26 + 48#64) 6) = a1)
    (eb0 : pack (readWords s.mem (s.readReg64 .x28) 6) = b0)
    (eb1 : pack (readWords s.mem (s.readReg64 .x28 + 48#64) 6) = b1)
    (ha0 : a0 < modulus) (ha1 : a1 < modulus) (hb0 : b0 < modulus) (hb1 : b1 < modulus) :
    Nonempty (CrossWritten s (runDecoded crossTerm s) ((a0+a1)*(b0+b1))) := by
  let left := runDecoded leftSum s
  let right := runDecoded rightSum left
  let ready := runDecoded crossRight right
  let product := runDecoded productCode ready
  let out := runDecoded (stackStoreWide 192) product
  obtain ⟨leftWords, first⟩ := left_sum s a
  have rightRead : ReadWords left.mem (left.readReg64 .x28) 12 := by
    change ReadWords (runDecoded leftSum s).mem _ 12
    rw [first.memory, first.right]
    exact b
  obtain ⟨rightWordsCalc, leftKept, second⟩ := right_sum left rightRead
  have before := first.toStable.trans second.toStable
  have beforeWrite : WriteWords right.mem (crossAddress right) 6 := by
    intro i fits
    change (runDecoded rightSum left).mem.canWrite
      ((runDecoded rightSum left).sp + _ + BitVec.ofNat 64 (8*i)) 8 = true
    rw [before.memory, before.stack]
    exact scratchWrite i (by omega)
  obtain ⟨spill, src, sp, status, dest, link, _, _, sum⟩ :=
    cross_right right (before.stack ▸ align) beforeWrite
  have spill : ready.mem = writeWords s.mem (crossAddress s) (atLane right 0) 6 := by
    have actual : ready.mem = _ := spill
    rw [actual, before.memory, crossAddress, before.stack]
    rfl
  have src : ready.readReg64 .x25 = crossAddress s := by
    have written : ready.readReg64 .x25 = crossAddress right := src
    rw [written, crossAddress, before.stack]
    rfl
  have rightGrant : ReadWords ready.mem (ready.readReg64 .x25) 6 := by
    rw [spill, src]
    intro i fits
    exact writeWords_canRead _ _ _ _ _ _ (scratchRead i fits)
  obtain ⟨prod, kept⟩ := product_value ready (readWords_grants_from_table rightGrant)
  have rightBytes : rightWords ready = rowWords right 0 6 := by
    have shape : rightWords ready = readWords ready.mem (ready.readReg64 .x25) 6 := by
      simp [rightWords, digit, readWords, range_six]
    rw [shape, src, spill, readWords_written _ _ _ _ (by decide)]
    exact (read_at_lane right).2.1
  have leftValue : pack (multiplicand ready) = a0 + a1 := by
    have sum : multiplicand ready = multiplicand right := sum
    rw [sum, leftKept, leftWords, sum_value _ _ (readWords_length _ _ _) (readWords_length _ _ _)
      (by rwa [ea0]) (by rwa [ea1]), ea0, ea1]
  have rightValue : pack (rightWords ready) = b0 + b1 := by
    have sameMem : left.mem = s.mem := first.memory
    have samePtr : left.readReg64 .x28 = s.readReg64 .x28 := first.right
    rw [rightBytes, rightWordsCalc, sameMem, samePtr,
      sum_value _ _ (readWords_length _ _ _) (readWords_length _ _ _) (by rwa [eb0]) (by rwa [eb1]), eb0, eb1]
  have finalSP : product.sp = s.sp := kept.stack.trans (sp.trans before.stack)
  have finalMem : product.mem = writeWords s.mem (crossAddress s) (atLane right 0) 6 := kept.memory.trans spill
  have outputGrant : WriteWords product.mem (product.sp + BitVec.ofNat 64 192) 12 := by
    rw [finalMem, finalSP]
    intro i fits
    rw [writeWords_canWrite]
    exact scratchWrite i fits
  obtain ⟨write, final⟩ := store_wide product 192 (finalSP ▸ align) outputGrant
  have outMem : out.mem = writeWords (writeWords s.mem (crossAddress s) (atLane right 0) 6)
      (crossAddress s) (atLane product 0) 12 := by rw [write, finalMem, finalSP]; rfl
  have endSP : out.sp = s.sp := final.stack.trans finalSP
  have outRegisters (r : BitVec 5) : out.readReg64 (.gpr r) = product.readReg64 (.gpr r) := by
    have eq : out.regs = product.regs := final.regs
    simp only [Arm64.State.readReg64, eq]
  have answer : pack (readWords out.mem (crossAddress out) 12) = (a0+a1)*(b0+b1) := by
    have sameBase : crossAddress out = crossAddress s := by simp only [crossAddress, endSP]
    rw [outMem, sameBase]
    change pack (readWords (writeWords _ (crossAddress s) _ 12) (crossAddress s) 12) = _
    rw [readWords_written _ _ _ _ (by decide), (read_at_lane product).1]
    exact prod.trans (by rw [leftValue, rightValue])
  simp only [crossTerm, run_append]
  refine ⟨⟨atLane right 0, atLane product 0, outMem, answer, endSP,
    final.status.trans (kept.status.trans (status.trans before.status)), ?_, ?_⟩⟩
  · exact (outRegisters _).trans (kept.destination.trans (dest.trans before.destination))
  · exact (outRegisters _).trans (kept.link.trans (link.trans before.link))

end Crypto.BlsFp2Mul.ARM64
