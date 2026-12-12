import Proofs.Ed25519PublicKey.ARM64QualifiedReturn

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode decodedEvents decodedEvents_append frameEnterEvents
  save_code_events enteredState enter_code)
open Crypto.Poly1305.ARM64 (subImm reserve_locals reserveLocals)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

private def plain (pc next sp nextSP : BitVec 64) : InstructionObservation :=
  ⟨pc, next, sp, nextSP, []⟩

private def mulControl (pc sp : BitVec 64) : List InstructionObservation :=
  [plain pc (pc + 4#64) sp sp,
    plain (pc + 4#64) (pc + 4#64 + 4#64) sp sp,
    plain (pc + 4#64 + 4#64) (pc + 4#64 + 4#64 + 4#64) sp sp,
    plain (pc + 4#64 + 4#64 + 4#64) (pc + 4#64 + 4#64 + 4#64 + (2384#64 - 60#64)) sp sp]

private def encodeControl (pc sp : BitVec 64) : List InstructionObservation :=
  [plain pc (pc + 4#64) sp sp,
    plain (pc + 4#64) (pc + 4#64 + 4#64) sp sp,
    plain (pc + 4#64 + 4#64) (pc + 4#64 + 4#64 + (3792#64 - 72#64)) sp sp]

theorem multiplyEvents_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    mulEvents s = mulEvents t := by
  change mulControl s.pc s.sp = mulControl t.pc t.sp
  rw [pc, sp]

theorem encodeEvents_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    encodeEvents s = encodeEvents t := by
  change encodeControl s.pc s.sp = encodeControl t.pc t.sp
  rw [pc, sp]


private def openingControl (pc sp : BitVec 64) : List InstructionObservation :=
  [plain pc (pc + 4#64) sp sp,
    plain (pc + 4#64) (pc + 4#64 + 4#64) sp sp,
    plain (pc + 4#64 + 4#64) (pc + 4#64 + 4#64 + 4#64) sp sp,
    plain (pc + 4#64 + 4#64 + 4#64) (pc + 4#64 + 4#64 + 4#64 + (832#64 - 44#64)) sp sp]

private theorem save_events (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writes : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents save s =
      frameEnterEvents s.pc s.sp 96#64 ++ [plain (s.pc + 28#64) (s.pc + 32#64) (s.sp - 96#64) (s.sp - 288#64)] := by
  unfold save Crypto.Poly1305.ARM64.callerEnter
  rw [decodedEvents_append, save_code_events s 96#64 aligned frameAligned writes,
    enter_code s 96#64 aligned frameAligned writes]
  simp only [decodedEvents, instructionObservation, dataAccesses, subImm, List.cons.injEq, List.append_cancel_left_eq, and_true]
  have result := reserve_locals (enteredState s 96#64) 192#12
  change execute (subImm .sp .sp 192#12) (enteredState s 96#64) = _ at result
  change (⟨(enteredState s 96#64).pc, (execute (subImm .sp .sp 192#12) (enteredState s 96#64)).pc,
    (enteredState s 96#64).sp, (execute (subImm .sp .sp 192#12) (enteredState s 96#64)).sp, []⟩ :
      InstructionObservation) = _
  rw [result]
  simp [plain, enteredState, reserveLocals, State.advancePC, State.setPC, State.writeReg64]
  bv_omega

private theorem opening_setup_events (s : State) :
    decodedEvents (expandSetup ++ [.bl (832#64 - 44#64)]) s = openingControl s.pc s.sp := rfl

private theorem opening_shape {base : BitVec 64} {s : State} (ready : Opening base s) :
    openingEvents s = frameEnterEvents s.pc s.sp 96#64 ++
      [plain (s.pc + 28#64) (s.pc + 32#64) (s.sp - 96#64) (s.sp - 288#64)] ++
      openingControl (s.pc + 32#64) (s.sp - 288#64) := by
  unfold openingEvents
  rw [save_events s ready.aligned ready.frameAligned ready.write, opening_setup_events]
  unfold save
  rw [Crypto.Poly1305.ARM64.enter_caller s 192#12 ready.aligned ready.frameAligned ready.write]
  congr 2
  · change s.pc + 28#64 + 4#64 = _
    bv_omega
  · change s.sp - 96#64 - 192#64 = _
    bv_omega

theorem openingEvents_public {base : BitVec 64} {s t : State} (left : Opening base s) (right : Opening base t)
    (sp : s.sp = t.sp) : openingEvents s = openingEvents t := by
  rw [opening_shape left, opening_shape right, left.entry, right.entry, sp]


end Crypto.Ed25519.PublicKey.ARM64.Qualified
