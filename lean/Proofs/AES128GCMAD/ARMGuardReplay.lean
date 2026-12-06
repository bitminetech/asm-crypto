import Proofs.AES128GCMAD.ARMReject

namespace Crypto.AES128GCMAD.ARM64

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_canRead)
open Crypto.Poly1305.ARM64 (Replay callerEnter callerLeave checkStraightLine_permitted enter_caller
  fragment_replay localInstruction reserveLocals routineImage run_append)

private def code.entrance := callerEnter locals ++ inputHeader ++ inputLengthCheck
private def code.capacity := outputHeader ++ capacityCheck

def guardCode (s : State) : List Instr :=
  let entered := runDecoded (callerEnter locals) s
  let lengthChecked := runDecoded inputLengthCheck (runDecoded inputHeader entered)
  code.entrance ++ if lengthChecked.pc = entered.pc + 36#64 then
    let output := runDecoded outputHeader lengthChecked
    let capacityChecked := runDecoded capacityCheck output
    code.capacity ++ if capacityChecked.pc = output.pc + 8#64 then outputCountCheck else []
  else []

theorem guard_code_permitted (s : State) : (guardCode s).all localInstruction = true := by
  dsimp only [guardCode]
  split
  · split <;> decide +kernel
  · decide +kernel

set_option maxRecDepth 10000 in
theorem guard_replay (base : BitVec 64) (s : State) (access : OpenEntryAccess s)
    (pc : s.pc = base) (live : s.status = .Running) (loaded : ((routineImage instructions) base).CodeLoaded s.mem) :
    ∃ events : List InstructionObservation,
      Replay ((routineImage instructions) base) s (guardCode s) events (prologueAndGuards s) := by
  let entered := reserveLocals (enteredState s 96#64) locals
  let header := runDecoded inputHeader entered
  let lengthChecked := runDecoded inputLengthCheck header
  have prologue : runDecoded (callerEnter locals) s = entered :=
    enter_caller s locals access.aligned access.frameAligned access.frameWrite
  have enteredPC : entered.pc = base + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    rw [pc]
    simp [BitVec.add_assoc]
  have enteredMem : entered.mem = frameMem s 96#64 := rfl
  have input : entered.mem.canRead (entered.readReg64 .x2 + 16#64) 8 = true := by
    rw [enteredMem, show entered.readReg64 .x2 = s.readReg64 .x2 from rfl]
    exact writeWords_canRead _ _ _ _ _ _ access.inputRead
  obtain ⟨_, _, _, _, target, _, _, _, argumentMemory, _, argumentLive⟩ := input_header_effect entered input
  obtain ⟨_, lengthMemory, _, lengthLive, _⟩ := sealed_length_effect header
  have firstRun : runDecoded code.entrance s = lengthChecked := by
    simp only [code.entrance, run_append, prologue, lengthChecked, header]
  have firstLive : lengthChecked.status = .Running := lengthLive.trans (argumentLive.trans live)
  obtain ⟨front, ranFront⟩ := fragment_replay guard_layout.1 (by simpa using pc) loaded
    (by rw [show runDecoded (callerEnter locals ++ inputHeader ++ inputLengthCheck) s = _ from firstRun]; exact firstLive)
  change Replay _ s code.entrance front (runDecoded code.entrance s) at ranFront
  rw [firstRun] at ranFront
  have nextLoaded := ranFront.keeps_code (checkStraightLine_permitted guard_layout.1) loaded
  unfold guardCode prologueAndGuards preAuthGuard
  rw [prologue]
  change ∃ events, Replay _ s (code.entrance ++ (if lengthChecked.pc = entered.pc + 36#64 then _ else [])) events
    (if lengthChecked.pc = entered.pc + 36#64 then capacityGuard (runDecoded outputHeader lengthChecked) else lengthChecked)
  by_cases advances : lengthChecked.pc = entered.pc + 36#64
  · have secondAt : lengthChecked.pc = base + 0x44#64 := by
      rw [advances, enteredPC]
      simp [BitVec.add_assoc]
    have outputReady : lengthChecked.mem.canRead (lengthChecked.readReg64 .x23) 8 = true := by
      change lengthChecked.mem = header.mem at lengthMemory
      change header.mem = entered.mem at argumentMemory
      change header.readReg64 .x23 = entered.readReg64 .x4 at target
      rw [lengthMemory, argumentMemory, enteredMem,
        show lengthChecked.readReg64 .x23 = header.readReg64 .x23 from sealed_length_check_keeps header .x23 (by decide),
        target, show entered.readReg64 .x4 = s.readReg64 .x4 from rfl]
      exact writeWords_canRead _ _ _ _ _ _ access.outputRead
    let output := runDecoded outputHeader lengthChecked
    let reduced := runDecoded capacityCheck output
    obtain ⟨_, _, _, _, _, outputPC, outputLive⟩ := output_header_effect lengthChecked outputReady
    have secondRun : runDecoded code.capacity lengthChecked = reduced := by
      simp only [code.capacity, run_append, output, reduced]
    have secondLive : reduced.status = .Running := (capacity_effect output).2.2.2.1.trans (outputLive.trans firstLive)
    obtain ⟨middle, ranMiddle⟩ := fragment_replay guard_layout.2.1 secondAt nextLoaded
      (by rw [show runDecoded (outputHeader ++ capacityCheck) lengthChecked = _ from secondRun]; exact secondLive)
    change Replay _ lengthChecked code.capacity middle (runDecoded code.capacity lengthChecked) at ranMiddle
    rw [secondRun] at ranMiddle
    rw [if_pos advances, if_pos advances]
    unfold capacityGuard
    change ∃ events, Replay _ s (code.entrance ++ (code.capacity ++
      (if reduced.pc = output.pc + 8#64 then outputCountCheck else []))) events
      (if reduced.pc = output.pc + 8#64 then runDecoded outputCountCheck reduced else reduced)
    by_cases enoughHeader : reduced.pc = output.pc + 8#64
    · have thirdAt : reduced.pc = base + 0x54#64 := by
        change output.pc = _ at outputPC
        rw [enoughHeader, outputPC, secondAt]
        simp [BitVec.add_assoc]
      have thirdLoaded := ranMiddle.keeps_code (checkStraightLine_permitted guard_layout.2.1) nextLoaded
      have thirdLive : (runDecoded outputCountCheck reduced).status = .Running :=
        (output_count_effect reduced).2.2.2.1.trans secondLive
      obtain ⟨back, ranBack⟩ := fragment_replay guard_layout.2.2.1 thirdAt thirdLoaded thirdLive
      rw [if_pos enoughHeader, if_pos enoughHeader]
      exact ⟨front ++ (middle ++ back), ranFront.append (ranMiddle.append ranBack)⟩
    · rw [if_neg enoughHeader, if_neg enoughHeader, List.append_nil]
      exact ⟨front ++ middle, ranFront.append ranMiddle⟩
  · rw [if_neg advances, if_neg advances, List.append_nil]
    exact ⟨front, ranFront⟩

theorem rejection_replay (base : BitVec 64) (s : State) (access : OpenEntryAccess s)
    (rejected : (s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat < 16 ∨
      (s.mem.read64 (s.readReg64 .x4)).toNat < 24 + ((s.mem.read64 (s.readReg64 .x2 + 16#64)).toNat - 16))
    (pc : s.pc = base) (live : s.status = .Running) (loaded : ((routineImage instructions) base).CodeLoaded s.mem) :
    ∃ events : List InstructionObservation,
      Replay ((routineImage instructions) base) s (guardCode s ++ callerLeave locals) events (rejectedBeforeAuth s) := by
  obtain ⟨front, replay⟩ := guard_replay base s access pc live loaded
  have nextLoaded := replay.keeps_code (guard_code_permitted s) loaded
  have atReturn : (prologueAndGuards s).pc = base + BitVec.ofNat 64 leaveOffset := by
    rw [(reject_before_auth s access rejected).1, pc]
    rfl
  have returned : (rejectedBeforeAuth s).status = .Running := (reject_before_auth s access rejected).2.2.2.2.1.trans live
  obtain ⟨back, ranBack⟩ := fragment_replay guard_layout.2.2.2 atReturn nextLoaded returned
  exact ⟨front ++ back, replay.append ranBack⟩

end Crypto.AES128GCMAD.ARM64
