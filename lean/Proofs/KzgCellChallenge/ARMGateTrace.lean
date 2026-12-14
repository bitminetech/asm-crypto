import Proofs.KzgCellChallenge.ARMGate

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3000000
namespace Crypto.Kzg.CellChallenge.ARM64.Qualified

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents save_code_events frameEnterEvents decodedEvents_length)

def guardEvents (pc sp req cap next : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, req, 8⟩]⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, req + 16#64, 8⟩]⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
   ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
   ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩,
   ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
   ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
   ⟨pc + 28#64, pc + 32#64, sp, sp, [⟨false, cap, 8⟩]⟩,
   ⟨pc + 32#64, pc + 36#64, sp, sp, []⟩,
   ⟨pc + 36#64, pc + 40#64, sp, sp, []⟩,
   ⟨pc + 40#64, pc + 44#64, sp, sp, []⟩,
   ⟨pc + 44#64, pc + 48#64, sp, sp, []⟩,
   ⟨pc + 48#64, pc + 52#64, sp, sp, []⟩,
   ⟨pc + 52#64, next, sp, sp, []⟩]

theorem guard_events (s : State)
    (m : s.mem.canRead (s.readReg64 .x0) 8 = true)
    (n : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (capacity : s.mem.canRead (s.readReg64 .x1) 8 = true) :
    decodedEvents checkOps s = guardEvents s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x1)
      (runDecoded checkOps s).pc := by
  open Arm64 in
    simp (config := {decide := true}) [State.readReg64, Reg.x0, Reg.x1, RegFile.read] at m n capacity
  open Arm64 in
    simp (config := {decide := true}) [guardEvents, decodedEvents, instructionObservation, dataAccesses,
      checkOps, move, runDecoded, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      execMoveWide, execAddSubShift, execDataProc3, execAddSubImm, evalAddSub, execLdr, evalAddrMode,
      checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized,
      State.writeReg, State.readReg, State.readReg64, State.writeReg64, State.setPState,
      State.advancePC, State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x1, Reg.x2,
      Reg.x9, Reg.x10, Reg.x11, m, n, capacity, BitVec.add_assoc]
  rw [apply_ite State.sp]
  exact ite_self _

theorem initial_count (s : State) : (initialEvents s).length = 21 := by
  simp only [initialEvents, List.length_append, decodedEvents_length]
  rfl

theorem initial_trace (s : State) (h : EntryGrants s) :
    initialEvents s = frameEnterEvents s.pc s.sp 96#64 ++
      guardEvents (s.pc + 28#64) (s.sp - 96#64) (s.readReg64 .x0) (s.readReg64 .x1) (checked s).pc := by
  have m := frame_words s h (p := s.readReg64 .x0) (by simp)
  have n := frame_words s h (p := s.readReg64 .x0 + 16#64) (by simp)
  have cap := frame_words s h (p := s.readReg64 .x1) (by simp)
  rw [initialEvents, save_code_events s _ h.aligned h.frameAligned h.frameWrite,
    guard_events (framed s) m.1 n.1 cap.1]
  rfl

#print axioms initial_trace
end Crypto.Kzg.CellChallenge.ARM64.Qualified
