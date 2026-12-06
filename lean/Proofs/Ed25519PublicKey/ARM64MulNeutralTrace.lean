import Proofs.Ed25519PublicKey.ARM64NeutralPoint
import Proofs.Poly1305.ARM64MacTraceModel

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Reference.SHA512Block (Word)

private def neutralEvents (pc sp ptr : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨true, ptr, 8⟩, ⟨true, ptr + 8#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, ptr + 16#64, 8⟩, ⟨true, ptr + 24#64, 8⟩]⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem neutralCoordinate_observations (s : Arm64.State) (i : Fin 4)
    (write : ∀ j : Fin 4, s.mem.canWrite (neutralCoordBase s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    decodedEvents (neutralCoordinate i.val) s = neutralEvents s.pc s.sp (neutralCoordBase s i.val) := by
  have w0 := write 0
  have w1 := write 1
  have w2 := write 2
  have w3 := write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) :=
    (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 =
      BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [neutralCoordBase, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at w0 w1 w2 w3
  by_cases v : i.val = 1 ∨ i.val = 2 <;>
    simp (config := {decide := true}) [decodedEvents, neutralEvents, instructionObservation, dataAccesses,
      neutralCoordinate, neutralCoordBase, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.execMoveWide, Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.writeSized,
      off, w0, w1, w2, w3, BitVec.add_assoc, v]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem neutralCoordinate_status (s : Arm64.State) (i : Fin 4)
    (write : ∀ j : Fin 4, s.mem.canWrite (neutralCoordBase s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    (runDecoded (neutralCoordinate i.val) s).status = s.status := by
  have w0 := write 0
  have w1 := write 1
  have w2 := write 2
  have w3 := write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) :=
    (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 =
      BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [neutralCoordBase, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at w0 w1 w2 w3
  by_cases v : i.val = 1 ∨ i.val = 2 <;>
    simp (config := {decide := true}) [runDecoded,
      neutralCoordinate, neutralCoordBase, Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm,
      Arm64.execMoveWide, Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned,
      Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64,
      Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.writeSized,
      off, w0, w1, w2, w3, BitVec.add_assoc, v]

private theorem neutralCoordinate_cursor (s : Arm64.State) (i : Fin 4)
    (write : ∀ j : Fin 4, s.mem.canWrite (neutralCoordBase s i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    (runDecoded (neutralCoordinate i.val) s).pc = s.pc + 16#64 := by
  have seq := neutralCoordinate_observations s i write
  have last : (decodedEvents (neutralCoordinate i.val) s)[3]?.map InstructionObservation.nextPC =
      some (s.pc + 16#64) := by rw [seq]; rfl
  change some (runDecoded (neutralCoordinate i.val) s).pc = some (s.pc + 16#64) at last
  exact Option.some.inj last

private theorem neutralPrefix_grant (s : Arm64.State)
    (grants : ∀ j : Fin 16, s.mem.canWrite (s.readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true) (i : Fin 4) :
    ∀ j : Fin 4, (neutralPrefix s i.val).mem.canWrite
      (neutralCoordBase (neutralPrefix s i.val) i.val + BitVec.ofNat 64 (8 * j.val)) 8 = true := by
  intro j
  have prev := neutralPrefix_effect s grants i.val (by have := i.isLt; omega)
  rw [prev.1, Crypto.HMACSHA256.ARM64.writeWords_canWrite, neutralCoordBase, prev.2.1,
    BitVec.add_assoc, ← BitVec.ofNat_add, show 32 * i.val + 8 * j.val = 8 * (4 * i.val + j.val) by omega]
  exact grants ⟨4 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩

theorem neutralCode_cursorStatus (s : Arm64.State)
    (grants : ∀ j : Fin 16, s.mem.canWrite (s.readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    (runDecoded neutralCode s).pc = s.pc + 64#64 ∧ (runDecoded neutralCode s).status = s.status := by
  have stepAt (n : Nat) (bound : n ≤ 4) :
      (neutralPrefix s n).pc = s.pc + BitVec.ofNat 64 (16 * n) ∧ (neutralPrefix s n).status = s.status := by
    induction n with
    | zero => simp [neutralPrefix]
    | succ n ih =>
      let i : Fin 4 := ⟨n, by omega⟩
      have write := neutralPrefix_grant s grants i
      obtain ⟨pc, live⟩ := ih (by omega)
      refine ⟨?_, (neutralCoordinate_status _ i write).trans live⟩
      have next := neutralCoordinate_cursor _ i write
      rw [neutralPrefix, show (runDecoded (neutralCoordinate n) (neutralPrefix s n)).pc = _ from next,
        pc, BitVec.add_assoc, ← show BitVec.ofNat 64 16 = 16#64 from rfl, ← BitVec.ofNat_add, Nat.mul_succ]
  have result := stepAt 4 (by decide)
  rw [neutralPrefix_run s 4] at result
  exact result

set_option maxRecDepth 8192 in
theorem neutralCode_tracePublic {s t : Arm64.State}
    (a : ∀ j : Fin 16, s.mem.canWrite (s.readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true)
    (b : ∀ j : Fin 16, t.mem.canWrite (t.readReg64 .x15 + BitVec.ofNat 64 (8 * j.val)) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (ptr : s.readReg64 .x15 = t.readReg64 .x15) :
    decodedEvents neutralCode s = decodedEvents neutralCode t ∧
      (runDecoded neutralCode s).pc = (runDecoded neutralCode t).pc := by
  have steps : ∀ n ≤ 4, let code := (List.range n).flatMap neutralCoordinate
      decodedEvents code s = decodedEvents code t ∧ (neutralPrefix s n).pc = (neutralPrefix t n).pc := by
    intro n bound
    induction n with
    | zero => exact ⟨rfl, pc⟩
    | succ n ih =>
      let j : Fin 4 := ⟨n, by omega⟩
      obtain ⟨before, heads⟩ := ih (by omega)
      have left := neutralPrefix_effect s a n (by omega)
      have right := neutralPrefix_effect t b n (by omega)
      have grantS := neutralPrefix_grant s a j
      have grantT := neutralPrefix_grant t b j
      have samePtr : neutralCoordBase (neutralPrefix s n) n = neutralCoordBase (neutralPrefix t n) n := by
        unfold neutralCoordBase
        rw [left.2.1, right.2.1, ptr]
      have sameStack := left.2.2.1.trans (sp.trans right.2.2.1.symm)
      have both : decodedEvents (neutralCoordinate n) (neutralPrefix s n) =
          decodedEvents (neutralCoordinate n) (neutralPrefix t n) := by
        rw [neutralCoordinate_observations _ j grantS, neutralCoordinate_observations _ j grantT, heads, sameStack, samePtr]
      have endS := neutralCoordinate_cursor _ j grantS
      have endT := neutralCoordinate_cursor _ j grantT
      refine ⟨?_, endS.trans ((congrArg (· + 16#64) heads).trans endT.symm)⟩
      dsimp only
      rw [List.range_succ, List.flatMap_append, decodedEvents_append, decodedEvents_append,
        ← neutralPrefix_run s, ← neutralPrefix_run t]
      exact congrArg₂ List.append before both
  have last := steps 4 (by decide)
  exact ⟨last.1, (congrArg Arm64.State.pc (neutralPrefix_run s 4)).symm.trans
    (last.2.trans (congrArg Arm64.State.pc (neutralPrefix_run t 4)))⟩

end Crypto.Ed25519.PublicKey.ARM64
