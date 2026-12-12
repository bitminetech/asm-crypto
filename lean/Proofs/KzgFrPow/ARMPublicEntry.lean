import Proofs.KzgFrPow.ARMResult
import Proofs.AES128CTR.ARM64PublicFragment
import Proofs.KzgFrInverse.ARMCopyTrace

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents saveCode save_code_events enter_code)
open Crypto.Kzg.FrInverse.ARM64 (copyPair)

theorem split_replay {program : Program} (a b : List Instr) {s out : State} {events : List InstructionObservation}
    (walk : Replay program s (a ++ b) events out) :
    ∃ ea eb, events = ea ++ eb ∧ Replay program s a ea (runDecoded a s) ∧
      Replay program (runDecoded a s) b eb out := by
  induction a generalizing s events with
  | nil => exact ⟨[], events, rfl, .nil _ walk.running, walk⟩
  | cons i tail ih =>
    cases walk with
    | step running site fetch later =>
      obtain ⟨left, right, exactEvents, before, after⟩ := ih later
      exact ⟨_ :: left, right, congrArg (_ :: ·) exactEvents, .step running site fetch before, after⟩

structure PublicCall (s t : State) : Prop where
  stack : s.sp = t.sp
  basePointer : s.readReg64 .x0 = t.readReg64 .x0
  exponentPointer : s.readReg64 .x1 = t.readReg64 .x1
  resultPointer : s.readReg64 .x2 = t.readReg64 .x2
  returnAddress : s.readReg64 .lr = t.readReg64 .lr
  exponent : exponentAt s = exponentAt t

private theorem entry_replay {base : Word} (c : Invocation base) :
    ∃ events, Replay (imageAt base .power) c.cpu initializeCode events (initialized c.cpu) := by
  have effect := initialization_effect c.cpu c.initialGrants
  have alive := (congrArg State.status effect).trans ((initialization_result c.cpu c.initialGrants).2.2.1.trans c.ready)
  have atEntry : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  obtain ⟨events, replay⟩ := fragment_replay initialize_fetched atEntry c.code alive
  exact ⟨events, effect ▸ replay⟩

private def reserveLocals : Instr := .addSubImm .W64 .SUB .sp .sp 96 false

private def entryTail := (initializeCode.drop 8)

private theorem entry_parts : initializeCode = saveCode 96#64 ++ [reserveLocals] ++ entryTail := by decide +kernel

private def assignInputs := entryTail.take 4
private def loadInputs := entryTail.drop 4

private theorem tail_split : entryTail = assignInputs ++ loadInputs := by decide +kernel

private theorem input_setup (s : State) (g : SaveGrants s) :
    runDecoded assignInputs (runDecoded [reserveLocals] (Crypto.HMACSHA256.ARM64.enteredState s 96#64)) =
      setupState s := by
  have equal := setup_effect s g
  have split : setup = saveCode 96#64 ++ [reserveLocals] ++ assignInputs := by decide +kernel
  rw [split, Crypto.Poly1305.ARM64.run_append, Crypto.Poly1305.ARM64.run_append,
    enter_code s 96#64 g.aligned g.saveAligned g.writes] at equal
  exact equal

private theorem saved_input (s : State) : (Crypto.HMACSHA256.ARM64.enteredState s 96#64).readReg64 .x0 = s.readReg64 .x0 := by
  simp [Crypto.HMACSHA256.ARM64.enteredState, State.readReg64, State.setMem, State.writeReg64,
    State.setPC, RegFile.read, RegFile.write, Reg.x0, Reg.x29]

theorem paired_entry {base : Word} (a b : Invocation base) (pub : PublicCall a.cpu b.cpu) :
    ∃ events, events.length = 24 ∧ LinkedExecution (imageAt base) a.cpu events (initialized a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (initialized b.cpu) := by
  obtain ⟨ev, left⟩ := entry_replay a
  obtain ⟨other, right⟩ := entry_replay b
  have pc := a.pc.trans b.pc.symm
  have ga := a.saveGrants
  have gb := b.saveGrants
  have steps : ev = other := by
    rw [entry_parts, List.append_assoc] at left right
    obtain ⟨saveA, afterA, evA, keptA, tailA⟩ := split_replay (saveCode 96#64) _ left
    obtain ⟨saveB, afterB, evB, keptB, tailB⟩ := split_replay (saveCode 96#64) _ right
    have saveEq : saveA = saveB := by
      rw [keptA.decoded_events, keptB.decoded_events,
        save_code_events a.cpu _ ga.aligned ga.saveAligned ga.writes,
        save_code_events b.cpu _ gb.aligned gb.saveAligned gb.writes, pc, pub.stack]
    rw [enter_code a.cpu _ ga.aligned ga.saveAligned ga.writes] at tailA
    rw [enter_code b.cpu _ gb.aligned gb.saveAligned gb.writes] at tailB
    let savedA := Crypto.HMACSHA256.ARM64.enteredState a.cpu 96#64
    let savedB := Crypto.HMACSHA256.ARM64.enteredState b.cpu 96#64
    obtain ⟨reserveA, codeA, tailEqA, allocA, codeRunA⟩ := split_replay [reserveLocals] entryTail tailA
    obtain ⟨reserveB, codeB, tailEqB, allocB, codeRunB⟩ := split_replay [reserveLocals] entryTail tailB
    have oldPC : savedA.pc = savedB.pc := congrArg (· + 28#64) pc
    have oldSP : savedA.sp = savedB.sp := congrArg (· - 96#64) pub.stack
    have observe : instructionObservation reserveLocals savedA = instructionObservation reserveLocals savedB :=
      sp_immediate_observation_eq .SUB 96 false _ _ oldPC oldSP
    have reserveEq : reserveA = reserveB := by
      rw [allocA.decoded_events, allocB.decoded_events]
      exact congrArg (fun e => [e]) observe
    have active : PublicRegisters [0#5] (runDecoded [reserveLocals] savedA) (runDecoded [reserveLocals] savedB) := by
      refine ⟨congrArg InstructionObservation.nextPC observe, congrArg InstructionObservation.nextSP observe, ?_⟩
      intro r hit
      simp only [List.mem_singleton] at hit
      subst r
      change savedA.readReg64 .x0 = savedB.readReg64 .x0
      exact (saved_input a.cpu).trans (pub.basePointer.trans (saved_input b.cpu).symm)
    rw [tail_split] at codeRunA codeRunB
    obtain ⟨assignA, loadA, endA, assignRunA, loadRunA⟩ := split_replay assignInputs loadInputs codeRunA
    obtain ⟨assignB, loadB, endB, assignRunB, loadRunB⟩ := split_replay assignInputs loadInputs codeRunB
    have noFlags : Crypto.AES128CTR.ARM64.needsFlags assignInputs = false := by decide +kernel
    have checked : checkPublicFragment [0#5] assignInputs = true := by decide +kernel
    have assignments := (replay_public assignRunA assignRunB active (by simp [noFlags]) checked).1
    rw [input_setup a.cpu ga] at loadRunA
    rw [input_setup b.cpu gb] at loadRunB
    have factA := setup_state a.cpu
    have factB := setup_state b.cpu
    have newSP := factA.2.1.trans ((congrArg (· - 192#64) pub.stack).trans factB.2.1.symm)
    have args : PublicRegisters [11#5, 12#5] (setupState a.cpu) (setupState b.cpu) := by
      refine ⟨factA.1.trans ((congrArg (· + 48#64) pc).trans factB.1.symm), newSP, ?_⟩
      intro r h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · exact factA.2.2.2.2.1.trans (pub.basePointer.trans factB.2.2.2.2.1.symm)
      · exact factA.2.2.2.2.2.1.trans ((congrArg (fun p => p - 192#64 + 32#64) pub.stack).trans factB.2.2.2.2.2.1.symm)
    let afterCopy := loadInputs.drop 4
    have copySplit : loadInputs = (copyPair ++ copyPair) ++ afterCopy := by decide +kernel
    rw [copySplit] at loadRunA loadRunB
    obtain ⟨inputA, dataA, copyEqA, inputRunA, dataRunA⟩ := split_replay (copyPair ++ copyPair) afterCopy loadRunA
    obtain ⟨inputB, dataB, copyEqB, inputRunB, dataRunB⟩ := split_replay (copyPair ++ copyPair) afterCopy loadRunB
    have source (c : Invocation base) : Crypto.P256.ModAdd.ARM64.ReadBlock (setupState c.cpu).mem ((setupState c.cpu).readReg64 .x11) := by
      rw [(setup_state c.cpu).2.2.2.2.1, (setup_state c.cpu).2.2.2.1]
      exact c.inputGrants.inputRead
    have target (c : Invocation base) : Crypto.P256.ModAdd.ARM64.WriteBlock (setupState c.cpu).mem ((setupState c.cpu).readReg64 .x12) := by
      rw [(setup_state c.cpu).2.2.2.2.2.1, (setup_state c.cpu).2.2.2.1]
      exact c.inputGrants.inputWrite
    have copies := Crypto.Kzg.FrInverse.ARM64.copy_trace_eq inputRunA inputRunB (source a) (source b) (target a) (target b) args
    have known : PublicRegisters [] (afterInput a.cpu) (afterInput b.cpu) := by
      have sa := after_input a.cpu a.inputGrants
      have sb := after_input b.cpu b.inputGrants
      exact ⟨sa.pc.trans ((congrArg (· + 0x40#64) pc).trans sb.pc.symm), sa.sp.trans
        ((congrArg (· - 192#64) pub.stack).trans sb.sp.symm), fun _ h => (List.not_mem_nil h).elim⟩
    let cursors := pointAtOne
    let write := afterCopy.drop 3
    have oneSplit : afterCopy = cursors ++ write := by decide +kernel
    rw [oneSplit] at dataRunA dataRunB
    obtain ⟨addressA, storeA, storeEqA, addrRunA, storeRunA⟩ := split_replay cursors write dataRunA
    obtain ⟨addressB, storeB, storeEqB, addrRunB, storeRunB⟩ := split_replay cursors write dataRunB
    have noAddressFlags : Crypto.AES128CTR.ARM64.needsFlags cursors = false := by decide +kernel
    have addressSafe : checkPublicFragment [] cursors = true := by decide +kernel
    have address := replay_public addrRunA addrRunB known (by simp only [noAddressFlags, Bool.false_eq_true, false_implies]) addressSafe
    have readsA := one_pointer (afterInput a.cpu) base ((after_input a.cpu a.inputGrants).pc.trans (congrArg (· + 0x40#64) a.pc))
    have readsB := one_pointer (afterInput b.cpu) base ((after_input b.cpu b.inputGrants).pc.trans (congrArg (· + 0x40#64) b.pc))
    have cursorA : runDecoded cursors (afterInput a.cpu) = assignOne (afterInput a.cpu) := one_pointer_effect _
    have cursorB : runDecoded cursors (afterInput b.cpu) = assignOne (afterInput b.cpu) := one_pointer_effect _
    have keys : PublicRegisters [11#5, 12#5] (runDecoded cursors (afterInput a.cpu)) (runDecoded cursors (afterInput b.cpu)) := by
      refine ⟨address.2.pc, address.2.stack, ?_⟩
      intro r h
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl
      · rw [cursorA, cursorB, readsA.1, readsB.1]
      · rw [cursorA, cursorB, readsA.2.1, readsB.2.1]
        exact known.stack
    have noStoreFlags : Crypto.AES128CTR.ARM64.needsFlags write = false := by decide +kernel
    have safeStore : checkPublicFragment [11#5, 12#5] write = true := by decide +kernel
    have loads := (replay_public storeRunA storeRunB keys (by simp only [noStoreFlags, Bool.false_eq_true, false_implies]) safeStore).1
    rw [evA, evB, tailEqA, tailEqB, saveEq, reserveEq, endA, endB, assignments, copyEqA, copyEqB, copies,
      storeEqA, storeEqB, address.1, loads]
  exact ⟨ev, left.event_count, replay_linked (routine := Image.power) left
    (checkStraightLine_permitted initialize_fetched), steps.symm ▸ replay_linked (routine := Image.power) right
    (checkStraightLine_permitted initialize_fetched)⟩

end Crypto.Kzg.FrPow.ARM64
