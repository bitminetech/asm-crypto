import Proofs.BlsFp6Sub.RISCVCallLayout

namespace Crypto.BlsFp6Sub.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp2Add.RISCV64 (reservedMemory)
local notation "Fp2Boundary" => Crypto.BlsFp2Sub.RISCV64.Boundary
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots frameSlot_index aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (callerLeave savedBase frameSlotAddress savedOffset
  caller_return_memory caller_return_pc caller_return_stack caller_return_slot)
open Crypto.AES128CTR.RISCV64 (run_core)

local notation "F2" => Crypto.BlsFp2Sub.RISCV64.execute
local notation "F2dst" => Crypto.BlsFp2Sub.RISCV64.destination
local notation "F2left" => Crypto.BlsFp2Sub.RISCV64.left
local notation "F2right" => Crypto.BlsFp2Sub.RISCV64.right
local notation "F2stack" => Crypto.BlsFp2Sub.RISCV64.stack
local notation "F2table" => Crypto.BlsFp2Sub.RISCV64.constants

private theorem table_untouched (s curr : CPU) (b : Boundary s) (i : Fin 3)
    (progress : MemoryProgress s curr i.val) :
    readWords curr.mem (constants s).base = modulusWords := by
  rw [← b.modulus]
  apply words_from_read
  intro k
  have word : curr.mem.read64 ((constants s).base + BitVec.ofNat 64 (8 * k.val)) =
      s.mem.read64 ((constants s).base + BitVec.ofNat 64 (8 * k.val)) := by
    apply read64_eq_of_cells
    intro j
    let p := (constants s).base + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j.val
    have tableByte : (constants s).Contains p := by
      change (constants s).Contains ((constants s).base + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ b.constantsValid
      change 8 * k.val + j.val < 48
      have := k.isLt
      have := j.isLt
      omega
    exact clean_before_read s curr b i.val progress p
      (fun held => b.separateTable _ ⟨held, tableByte⟩)
      (fun lane _ written => b.outputTable _ ⟨coefficient_in_full b.dstValid lane written, tableByte⟩)
  rw [word]
  fin_cases k <;> simp [readWords, nthWord, BitVec.add_zero]

structure EntryFacts (s curr call : CPU) (lane : Fin 3) : Prop where
  output : F2dst call = coefficientRegion (destination s).base lane
  frame : F2stack call = nestedArea s
  expected : Crypto.BlsFp2Sub.RISCV64.subtracted call = expectedCoefficient s lane
  boundary : Fp2Boundary call

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
theorem entry_facts (s curr : CPU) (b : Boundary s) (lane : Fin 3)
    (ready : Ready s curr lane) (progress : MemoryProgress s curr lane.val) :
    EntryFacts s curr (dispatch lane curr) lane := by
  let call := dispatch lane curr
  obtain ⟨out, inputLeft, inputRight, frame, pool⟩ := child_addresses s curr lane ready
  have even (d : BitVec 64) (h : d.toNat % 2 = 0) : (s.pc + d).toNat % 2 = 0 := by
    rw [BitVec.toNat_add]
    have := b.evenPC
    omega
  have atLeaf : call.pc.toNat % 2 = 0 := by
    rw [dispatch_target s lane curr ready.pc]
    exact even _ (by decide)
  have link : (call.reg 1#5).toNat % 2 = 0 := by
    rw [dispatch_link, ready.pc, BitVec.add_assoc]
    exact even _ (by fin_cases lane <;> decide)
  have leftData : Crypto.BlsFp2Sub.RISCV64.readCoefficients call.mem (F2left call).base =
      readFp2 s.mem (coefficientRegion (left s).base lane).base := by
    rw [inputLeft, dispatch_mem]
    exact clean_input s curr b lane progress (left s) b.leftValid rfl b.separateLeft b.aliasLeft
  have rightData : Crypto.BlsFp2Sub.RISCV64.readCoefficients call.mem (F2right call).base =
      readFp2 s.mem (coefficientRegion (right s).base lane).base := by
    rw [inputRight, dispatch_mem]
    exact clean_input s curr b lane progress (right s) b.rightValid rfl b.separateRight b.aliasRight
  refine ⟨out, frame, ?_, ?_⟩
  · unfold Crypto.BlsFp2Sub.RISCV64.subtracted expectedCoefficient
    rw [leftData, rightData]
  · refine ⟨atLeaf, link, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [out]
      exact coefficient_valid _ b.dstValid lane
    · rw [inputLeft]
      exact coefficient_valid _ b.leftValid lane
    · rw [inputRight]
      exact coefficient_valid _ b.rightValid lane
    · rw [pool]
      exact b.constantsValid
    · rw [frame]
      exact nested_valid s b
    · rw [frame, inputLeft]
      intro p hit
      exact b.separateLeft p ⟨nested_in_stack s p hit.1, coefficient_in_full b.leftValid lane hit.2⟩
    · rw [frame, inputRight]
      intro p hit
      exact b.separateRight p ⟨nested_in_stack s p hit.1, coefficient_in_full b.rightValid lane hit.2⟩
    · rw [frame, out]
      intro p hit
      exact b.separateOutput p ⟨nested_in_stack s p hit.1, coefficient_in_full b.dstValid lane hit.2⟩
    · rw [frame, pool]
      intro p hit
      exact b.separateTable p ⟨nested_in_stack s p hit.1, hit.2⟩
    · rw [out, pool]
      intro p hit
      exact b.outputTable p ⟨coefficient_in_full b.dstValid lane hit.1, hit.2⟩
    · rw [out, inputLeft]
      exact coefficient_alias b.dstValid b.leftValid b.aliasLeft lane
    · rw [out, inputRight]
      exact coefficient_alias b.dstValid b.rightValid b.aliasRight lane
    · rw [leftData]
      exact b.leftCanonical lane
    · rw [rightData]
      exact b.rightCanonical lane
    · rw [pool, dispatch_mem]
      exact table_untouched s curr b lane progress

end Crypto.BlsFp6Sub.RISCV64
