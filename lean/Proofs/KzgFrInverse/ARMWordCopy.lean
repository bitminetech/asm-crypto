import Proofs.KzgFrInverse.ARMCode
import Proofs.ARM64.ImportedCallerEntry
import Proofs.Poly1305.ARM64Linked

namespace Crypto.Kzg.FrInverse.ARM64

open Arm64
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside read64_eq_of_cells)

def copyTwo (m : Arm64.Memory) (source destination : BitVec 64) : Arm64.Memory :=
  (m.write64 destination (m.read64 source)).write64 (destination + 8#64) (m.read64 (source + 8#64))

def copiedPair (s : State) : State :=
  let source := s.readReg64 .x11
  let destination := s.readReg64 .x12
  let registers := (((s.writeReg64 .x9 (s.mem.read64 source)).writeReg64 .x10
    (s.mem.read64 (source + 8#64))).writeReg64 .x11 (source + 16#64)).writeReg64 .x12 (destination + 16#64)
  (registers.setMem (copyTwo s.mem source destination)).setPC (s.pc + 8#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem pair_effect (s : State)
    (read0 : s.mem.canRead (s.readReg64 .x11) 8 = true)
    (read1 : s.mem.canRead (s.readReg64 .x11 + 8#64) 8 = true)
    (write0 : s.mem.canWrite (s.readReg64 .x12) 8 = true)
    (write1 : s.mem.canWrite (s.readReg64 .x12 + 8#64) 8 = true) :
    runDecoded copyPair s = copiedPair s := by
  have r0 : s.mem.canRead (s.regs.regs 11#5) 8 = true := read0
  have r1 : s.mem.canRead (s.regs.regs 11#5 + 8#64) 8 = true := read1
  have w0 : s.mem.canWrite (s.regs.regs 12#5) 8 = true := write0
  have w1 : s.mem.canWrite (s.regs.regs 12#5 + 8#64) 8 = true := write1
  simp (config := {decide := true}) [copyPair, copiedPair, copyTwo, runDecoded, execInstWithSvc, execLdp,
    execStp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    Memory.writeSized, MemWidth.bytes, State.setMem, State.setPC, State.advancePC, State.readReg,
    State.writeReg, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, Reg.x9, Reg.x10,
    Reg.x11, Reg.x12, BitVec.add_assoc, r0, r1, w0, w1]
  funext i
  by_cases same : i = 11#5 <;> simp [same]

theorem pair_registers (s : State) :
    (copiedPair s).readReg64 .x11 = s.readReg64 .x11 + 16#64 ∧
      (copiedPair s).readReg64 .x12 = s.readReg64 .x12 + 16#64 ∧
      (copiedPair s).pc = s.pc + 8#64 ∧ (copiedPair s).sp = s.sp ∧
      (copiedPair s).status = s.status ∧
      (copiedPair s).mem = copyTwo s.mem (s.readReg64 .x11) (s.readReg64 .x12) := by
  simp (config := {decide := true}) [copiedPair, State.writeReg64, State.readReg64, State.setMem,
    State.setPC, RegFile.read, RegFile.write, Reg.x9, Reg.x10, Reg.x11, Reg.x12]

theorem copy_two_words (m : Arm64.Memory) (source destination : BitVec 64) :
    copyTwo m source destination = writeWords m destination (wordAt (readLimbs m source)) 2 := by
  simp [copyTwo, writeWords, wordAt, readLimbs]

theorem copy_preserves_remaining (s : State)
    (input : Region.Valid ⟨s.readReg64 .x11, 32⟩)
    (output : Region.Valid ⟨s.readReg64 .x12, 32⟩)
    (separate : Region.Disjoint ⟨s.readReg64 .x11, 32⟩ ⟨s.readReg64 .x12, 32⟩)
    (off : Nat) (fits : off + 8 ≤ 32) :
    (copiedPair s).mem.read64 (s.readReg64 .x11 + BitVec.ofNat 64 off) =
      s.mem.read64 (s.readReg64 .x11 + BitVec.ofNat 64 off) := by
  rw [(pair_registers s).2.2.2.2.2, copy_two_words]
  apply read64_eq_of_cells
  intro byte
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  let source : Region := ⟨s.readReg64 .x11, 32⟩
  let destination : Region := ⟨s.readReg64 .x12, 32⟩
  have inside : source.Contains (source.base + BitVec.ofNat 64 (off + byte.val)) :=
    caller_region_contains_offset source input _ (by change off + byte.val < 32; have := byte.isLt; omega)
  have apart : ¬ destination.Contains (source.base + BitVec.ofNat 64 (off + byte.val)) :=
    fun contains => separate _ ⟨inside, contains⟩
  have distance := caller_outside_delta destination output _ apart
  exact writeWords_outside _ _ _ 2 _ (by exact (show 16 ≤ 32 by decide).trans distance)

theorem copy_keeps (s : State) :
    (copiedPair s).readReg64 .x19 = s.readReg64 .x19 ∧
      (copiedPair s).readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [copiedPair, State.writeReg64, State.readReg64, State.setMem,
    State.setPC, RegFile.read, RegFile.write, Reg.x19, Reg.x20]

theorem four_effect (s : State)
    (input : Region.Valid ⟨s.readReg64 .x11, 32⟩)
    (output : Region.Valid ⟨s.readReg64 .x12, 32⟩)
    (separate : Region.Disjoint ⟨s.readReg64 .x11, 32⟩ ⟨s.readReg64 .x12, 32⟩)
    (read : ReadBlock s.mem (s.readReg64 .x11)) (write : WriteBlock s.mem (s.readReg64 .x12)) :
    let out := runDecoded (copyPair ++ copyPair) s
    out.mem = writeLimbs s.mem (s.readReg64 .x12) (readLimbs s.mem (s.readReg64 .x11)) ∧
      out.sp = s.sp ∧ out.pc = s.pc + 16#64 ∧ out.status = s.status ∧
      out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 := by
  let t := copiedPair s
  rcases pair_registers s with ⟨source, destination, pc, sp, status, mem⟩
  have third := copy_preserves_remaining s input output separate 16 (by decide)
  have fourth := copy_preserves_remaining s input output separate 24 (by decide)
  have read0 : t.mem.canRead (t.readReg64 .x11) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x11 = _ from source]
    exact writeWords_canRead _ _ _ _ _ _ read.third
  have read1 : t.mem.canRead (t.readReg64 .x11 + 8#64) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x11 = _ from source, BitVec.add_assoc]
    exact writeWords_canRead _ _ _ _ _ _ read.fourth
  have write0 : t.mem.canWrite (t.readReg64 .x12) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x12 = _ from destination, writeWords_canWrite]
    exact write.third
  have write1 : t.mem.canWrite (t.readReg64 .x12 + 8#64) 8 = true := by
    rw [show t.mem = _ from mem, copy_two_words, show t.readReg64 .x12 = _ from destination,
      writeWords_canWrite, BitVec.add_assoc]
    exact write.fourth
  simp only [run_append, pair_effect s read.first read.second write.first write.second]
  rw [show runDecoded copyPair (copiedPair s) = copiedPair t from pair_effect t read0 read1 write0 write1]
  rcases pair_registers t with ⟨_, _, next, stack, live, memory⟩
  have firstKeeps := copy_keeps s
  have lastKeeps := copy_keeps t
  refine ⟨?_, stack.trans sp, ?_, live.trans status, lastKeeps.1.trans firstKeeps.1,
    lastKeeps.2.trans firstKeeps.2⟩
  · have join : 16#64 + 8#64 = 24#64 := by decide +kernel
    rw [memory, copyTwo, show t.readReg64 .x11 = _ from source, show t.readReg64 .x12 = _ from destination,
      BitVec.add_assoc, BitVec.add_assoc, join, third, fourth, show t.mem = _ from mem]
    simp [copyTwo, writeLimbs, writeWords, wordAt, readLimbs]
  · rw [next, pc, BitVec.add_assoc]
    rfl

end Crypto.Kzg.FrInverse.ARM64
