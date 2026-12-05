import Proofs.BlsFpFromBytes64.ARMLoadMemory
import Proofs.BlsFpFromBytes64.ARMZero

namespace Crypto.BlsFpFromBytes64.ARM64

open Arm64
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords writeWords_canRead writeWords_canWrite)

structure Loading (initial current : State) (count : Nat) : Prop where
  pointers : Pointers initial current
  memory : current.mem = loadingMemory initial (2 * count)
  pc : current.pc = initial.pc + (40#64 + BitVec.ofNat 64 (16 * count))
  live : current.status = initial.status

def pairCode (n : Nat) : List Instr := loadPair (48 - 16 * n) (16 * n)

def pairs : Nat → List Instr
  | 0 => []
  | n + 1 => pairs n ++ pairCode n

theorem work_aligned {base : Word} (c : Invocation base) {s : State} (p : Pointers c.cpu s) :
    s.spAligned = true := by
  rw [State.spAligned, p.localStack, low_address]
  exact beq_iff_eq.mpr (aligned_sub _ _ (beq_iff_eq.mp c.alignedStack) (by decide))

theorem load_read {base : Word} (c : Invocation base) {s : State} {n : Nat} (facts : Loading c.cpu s n)
    (offset : Nat) (fits : offset + 8 ≤ 64) :
    s.mem.canRead ((input c.cpu).base + BitVec.ofNat 64 offset) 8 = true := by
  rw [facts.memory]
  unfold loadingMemory frameMem
  apply writeWords_canRead
  apply writeWords_canRead
  exact caller_region_read _ _ c.inputValid c.inputRead _ _ fits

theorem load_write {base : Word} (c : Invocation base) {s : State} {n : Nat} (facts : Loading c.cpu s n)
    (offset : Nat) (fits : offset + 8 ≤ 144) :
    s.mem.canWrite ((low c.cpu).base + BitVec.ofNat 64 offset) 8 = true := by
  rw [facts.memory]
  unfold loadingMemory frameMem
  simp only [writeWords_canWrite]
  let work := regionSlice (stack c.cpu) 32 144
  have room : 32 + 144 ≤ (stack c.cpu).bytes := by change _ ≤ 272; decide
  exact caller_region_write _ work (regionSlice_valid _ _ _ c.stackValid room)
    (fun p hit => c.stackWrite p (regionSlice_inside _ _ _ c.stackValid room p hit)) _ _ fits

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem load_pair {base : Word} (c : Invocation base) {s : State} {n : Nat} (facts : Loading c.cpu s n)
    (index : n < 4) : Loading c.cpu (runDecoded (pairCode n) s) (n + 1) := by
  let off := 48 - 16 * n
  let dest := 16 * n
  have src : loadSource s off = (input c.cpu).base + BitVec.ofNat 64 off := by
    simp only [loadSource, facts.pointers.input]
  have dst : loadTarget s dest = (low c.cpu).base + BitVec.ofNat 64 dest := by
    simp only [loadTarget, facts.pointers.localStack]
  have read0 := load_read c facts off (by dsimp [off]; omega)
  have read1 := load_read c facts (off + 8) (by dsimp [off]; omega)
  have write0 := load_write c facts dest (by dsimp [dest]; omega)
  have write1 := load_write c facts (dest + 8) (by dsimp [dest]; omega)
  simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at read1 write1
  rw [pairCode, load_pair_effect _ _ _ (work_aligned c facts.pointers)
    (src.symm ▸ read0) (src.symm ▸ read1) (dst.symm ▸ write0) (dst.symm ▸ write1)]
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simpa [decodedPair, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x20] using facts.pointers.input
  · simpa [decodedPair, State.setPC, State.setMem, State.readReg64, State.writeReg64,
      RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x19] using facts.pointers.result
  · exact facts.pointers.localStack
  · rw [decoded_pair_memory, src, dst, facts.memory]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [loading_decode_word c (2 * n) (off + 8) (by omega) (by dsimp [off]; omega),
      loading_decode_word c (2 * n) off (by omega) (by dsimp [off]; omega)]
    have lowIndex : off + 8 = 56 - 8 * (2 * n) := by dsimp [off]; omega
    have highIndex : off = 56 - 8 * (2 * n + 1) := by dsimp [off]; omega
    have lowDest : dest = 8 * (2 * n) := by dsimp [dest]; omega
    have highDest : dest + 8 = 8 * (2 * n + 1) := by dsimp [dest]; omega
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
    rw [lowIndex, highIndex, highDest, lowDest]
    simp only [loadingMemory, writeWords, preparedWord, if_pos (show 2 * n < 8 by omega),
      if_pos (show 2 * n + 1 < 8 by omega)]
  · change s.pc + 16#64 = _
    rw [facts.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
  · exact facts.live

theorem pairs_load {base : Word} (c : Invocation base) (count : Nat) (valid : count ≤ 4) :
    Loading c.cpu (runDecoded (pairs count) (captured c.cpu)) count := by
  induction count with
  | zero =>
    have facts := capture_effect c
    exact ⟨facts.pointers, facts.memory, facts.pc, facts.live⟩
  | succ n induction =>
    rw [pairs, run_append]
    exact load_pair c (induction (by omega)) (by omega)

end Crypto.BlsFpFromBytes64.ARM64
