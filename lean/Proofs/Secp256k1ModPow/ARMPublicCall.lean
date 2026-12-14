import Proofs.Secp256k1ModPow.ARMPublicRounds
import Proofs.Secp256k1ModPow.ARMResult
import Proofs.HMACSHA256.ARM64FrameTrace

namespace Crypto.Secp256k1.ModPow.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256 (stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restoreCode saveCode enteredState enter_code
  save_code_events restore_code_events return_code frameReturnEvents writeWords_canRead)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted run_append)
open Crypto.P256.ModAdd.ARM64 (writeLimbs readLimbs wordAt)
open Crypto.X25519.Mul.ARM64 (mov movz)

def entryRegisters : RegisterSet := [0#5, 1#5, 2#5, 3#5]

def loopRegisters : RegisterSet := [19#5, 20#5, 21#5, 22#5]

structure SamePublic {base : Word} (a b : Invocation base) : Prop where
  arguments : PublicRegisters entryRegisters a.cpu b.cpu
  returnAddress : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
  exponentBits : exponentInput a.cpu = exponentInput b.cpu

private def allocateLocal : Arm64.Instr := .addSubImm .W64 .SUB .sp .sp 96 false
private def stackEntry : List Arm64.Instr := saveCode 96 ++ [allocateLocal]

private def openingFlow : PublicFlow :=
  [(mov .x19 .x3, [0#5, 1#5, 2#5, 19#5]),
   (mov .x20 .x1, [0#5, 2#5, 19#5, 20#5]),
   (mov .x21 .x2, [0#5, 19#5, 20#5, 21#5])] ++
  copyFlow .sp .x0 0 0 [19#5, 20#5, 21#5] ++
  copyFlow .sp .x21 32 40 [19#5, 20#5, 21#5] ++
  [(movz .x22 255, loopRegisters)]

private theorem entry_ops : enter = stackEntry ++ operations openingFlow := rfl

private theorem saved_entry {base : Word} (c : Invocation base) :
    runDecoded (saveCode 96) c.cpu = enteredState c.cpu 96 ∧
      decodedEvents (saveCode 96) c.cpu =
        Crypto.HMACSHA256.ARM64.frameEnterEvents c.cpu.pc c.cpu.sp 96 := by
  have aligned : c.cpu.spAligned = true := by
    change (c.cpu.sp &&& 15#64 == 0#64) = true
    rw [mask_aligned _ c.stackAlignment]
    rfl
  have frame := stackRegion_aligned c.cpu.sp 96 c.stackAlignment (by decide) (by have := c.stackSize; omega)
  exact ⟨enter_code _ _ aligned (mask_aligned _ frame) c.savedWrites,
    save_code_events _ _ aligned (mask_aligned _ frame) c.savedWrites⟩

private theorem entry_transfer {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    decodedEvents stackEntry a.cpu = decodedEvents stackEntry b.cpu ∧
      PublicRegisters entryRegisters (runDecoded stackEntry a.cpu) (runDecoded stackEntry b.cpu) := by
  obtain ⟨saveA, obsA⟩ := saved_entry a
  obtain ⟨saveB, obsB⟩ := saved_entry b
  have sp : (enteredState a.cpu 96).sp = (enteredState b.cpu 96).sp :=
    congrArg (fun p => p - 96#64) same.arguments.stack
  have pc : (enteredState a.cpu 96).pc = (enteredState b.cpu 96).pc :=
    congrArg (fun p => p + 28#64) same.arguments.pc
  have observation : instructionObservation allocateLocal (enteredState a.cpu 96) =
      instructionObservation allocateLocal (enteredState b.cpu 96) := sp_immediate_observation_eq .SUB 96 false
    (enteredState a.cpu 96) (enteredState b.cpu 96) pc sp
  have one : decodedEvents stackEntry a.cpu = decodedEvents stackEntry b.cpu := by
    rw [stackEntry, decodedEvents_append, decodedEvents_append, saveA, saveB, obsA, obsB,
      same.arguments.pc, same.arguments.stack]
    change _ ++ [instructionObservation allocateLocal (enteredState a.cpu 96)] =
      _ ++ [instructionObservation allocateLocal (enteredState b.cpu 96)]
    rw [observation]
  refine ⟨one, ?_⟩
  rw [stackEntry, run_append, run_append, saveA, saveB]
  refine ⟨congrArg InstructionObservation.nextPC observation, congrArg InstructionObservation.nextSP observation, ?_⟩
  intro r hit
  have kept (s : Arm64.State) : (execute allocateLocal (enteredState s 96)).readReg64 (.gpr r) =
      s.readReg64 (.gpr r) := by
    simp only [entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit
    rcases hit with eq | eq | eq | eq <;> subst r <;> rfl
  exact (kept a.cpu).trans ((same.arguments.values r hit).trans (kept b.cpu).symm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1500000 in
private theorem opening_public {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    decodedEvents enter a.cpu = decodedEvents enter b.cpu ∧ PublicLoop a.loopStart b.loopStart := by
  obtain ⟨first, prepared⟩ := entry_transfer same
  have ready (c : Invocation base) : (runDecoded (operations openingFlow) (runDecoded stackEntry c.cpu)).status = .Running := by
    rw [← run_append, ← entry_ops, c.entered_exact]
    exact c.start_status
  obtain ⟨tail, out⟩ := paired_flow openingFlow prepared (fun h => by cases h)
    (by decide +kernel) (ready a) (ready b)
  rw [← run_append, ← run_append, ← entry_ops, a.entered_exact, b.entered_exact] at out
  refine ⟨?_, ⟨out.pc, out.stack, out.values _ (by decide), out.values _ (by decide), out.values _ (by decide),
    out.values _ (by decide), ?_⟩⟩
  · rw [entry_ops, decodedEvents_append, decodedEvents_append, first, tail]
  · rw [a.initialized.exponent, b.initialized.exponent,
      a.original_exp_after_save, b.original_exp_after_save]
    exact same.exponentBits

private theorem entry_path {base : Word} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (decodedEvents enter c.cpu) c.loopStart := by
  have pc : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have live : (runDecoded enter c.cpu).status = .Running := c.entered_exact ▸ c.start_status
  obtain ⟨_, started⟩ := fragment_replay entry_checked pc c.code live
  have head := replay_linked (imageAt := imageAt base) (routine := .exponentiate) started
    (checkStraightLine_permitted entry_checked)
  rw [started.decoded_events, c.entered_exact] at head
  exact head

private def leaveCopyFlow := copyFlow .x19 .sp 0 32 [19#5]

private theorem result_copy {base : Word} (c : Invocation base) :
    Copied c.loopEnd (runDecoded outputCopy c.loopEnd) .x19 .sp 0 32 := by
  exact copy_effect c.loopEnd .x19 .sp 0 32 (by decide) (by simpa using c.loop_result.ready.accReads)
    (by simpa using c.resultWritable)

private def afterCopy {base : Word} (c : Invocation base) := runDecoded outputCopy c.loopEnd
private def release {base : Word} (c : Invocation base) := runDecoded popLocal (afterCopy c)

attribute [local irreducible] Invocation.loopEnd Invocation.loopStart

private theorem exit_parts {base : Word} (c : Invocation base) :
    decodedEvents leave c.loopEnd =
      (decodedEvents outputCopy c.loopEnd ++ decodedEvents popLocal (afterCopy c)) ++
        decodedEvents (restoreCode 96) (release c) := by
  simp only [exit_shape, decodedEvents_append, run_append, afterCopy, release]

private theorem release_stack {base : Word} (c : Invocation base) :
    (release c).sp = c.loopEnd.sp + 96#64 := by
  unfold release
  rw [popLocal_effect]
  exact congrArg (fun p => p + 96#64) (result_copy c).stack

private theorem pop_memory (s : Arm64.State) : (runDecoded popLocal s).mem = s.mem := by
  rw [popLocal_effect]
  rfl

private theorem copy_memory {s out : Arm64.State} (cp : Copied s out .x19 .sp 0 32) :
    out.mem = outputMemory s := by
  simpa only [outputMemory, show BitVec.zeroExtend 64 (0 : BitVec 12) = 0#64 by rfl,
    BitVec.add_zero] using cp.memory

private theorem release_memory {base : Word} (c : Invocation base) :
    (release c).mem = outputMemory c.loopEnd :=
  (pop_memory (afterCopy c)).trans (copy_memory (result_copy c))

private theorem restored_at (s : Arm64.State) (link : Word) (aligned : s.spAligned = true)
    (readable : ∀ i : Fin 12, s.mem.canRead (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (ret : s.mem.read64 (s.sp + 8#64) = link) :
    decodedEvents (restoreCode 96) s = frameReturnEvents s.pc s.sp 96 link :=
  (restore_code_events s 96 aligned readable).trans (congrArg (frameReturnEvents s.pc s.sp 96) ret)

attribute [local irreducible] release in
private theorem release_aligned {base : Word} (c : Invocation base) : (release c).spAligned = true := by
  change ((release c).sp &&& 15#64 == 0#64) = true
  rw [release_stack, c.restoreAligned]
  rfl

attribute [local irreducible] release in
private theorem release_readable {base : Word} (c : Invocation base) (i : Fin 12) :
    (release c).mem.canRead ((release c).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  rw [release_stack, release_memory]
  exact writeWords_canRead c.loopEnd.mem (c.loopEnd.readReg64 .x19)
    (wordAt (readLimbs c.loopEnd.mem (c.loopEnd.sp + 32#64))) 4 _ 8 (c.restoreReadable i)

attribute [local irreducible] release in
private theorem release_link {base : Word} (c : Invocation base) :
    (release c).mem.read64 ((release c).sp + 8#64) = c.cpu.readReg64 .lr := by
  rw [release_stack, release_memory]
  exact c.saved_value 1

attribute [local irreducible] release in
private theorem return_events {base : Word} (c : Invocation base) :
    decodedEvents (restoreCode 96) (release c) =
      frameReturnEvents (release c).pc (release c).sp 96 (c.cpu.readReg64 .lr) :=
  restored_at (release c) (c.cpu.readReg64 .lr) (release_aligned c) (release_readable c) (release_link c)

private theorem pop_same (s t : Arm64.State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (ls : s.status = .Running) (lt : t.status = .Running) :
    decodedEvents popLocal s = decodedEvents popLocal t ∧
    (runDecoded popLocal s).pc = (runDecoded popLocal t).pc ∧
    (runDecoded popLocal s).sp = (runDecoded popLocal t).sp := by
  have ptr : PublicRegisters [] s t := ⟨pc, sp, by simp⟩
  let zero := movz .x0 0
  have live (x : Arm64.State) (h : x.status = .Running) : (runDecoded [zero] x).status = .Running := h
  obtain ⟨obs, after⟩ := paired_flow (fixedRegisters [] [zero]) ptr (fun h => by cases h)
    (by decide +kernel) (live s ls) (live t lt)
  have popped : instructionObservation (address .sp .sp 96) (execute zero s) =
      instructionObservation (address .sp .sp 96) (execute zero t) :=
    sp_immediate_observation_eq .ADD 96 false _ _ after.pc after.stack
  have event : instructionObservation zero s = instructionObservation zero t :=
    (List.cons.inj (show [instructionObservation zero s] = [instructionObservation zero t] from obs)).1
  refine ⟨?_, congrArg InstructionObservation.nextPC popped, congrArg InstructionObservation.nextSP popped⟩
  change [instructionObservation zero s, instructionObservation (address .sp .sp 96) (execute zero s)] =
    [instructionObservation zero t, instructionObservation (address .sp .sp 96) (execute zero t)]
  rw [event, popped]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 11000 in
private theorem closing_public {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    decodedEvents leave a.loopEnd = decodedEvents leave b.loopEnd := by
  have entry : PublicRegisters [19#5] a.loopEnd b.loopEnd := by
    refine ⟨a.loop_end_pc.trans b.loop_end_pc.symm,
      a.loop_stack.trans ((congrArg (fun p => p - 192#64) same.arguments.stack).trans b.loop_stack.symm), ?_⟩
    intro r h
    have eq : r = 19#5 := List.mem_singleton.mp h
    subst r
    exact a.loop_dest.trans ((same.arguments.values 3 (by decide)).trans b.loop_dest.symm)
  have bodyA := result_copy a
  have bodyB := result_copy b
  obtain ⟨output, copied⟩ := paired_flow leaveCopyFlow entry (fun h => by cases h) (by decide +kernel)
    (bodyA.status.trans a.loop_status) (bodyB.status.trans b.loop_status)
  obtain ⟨pop, nextPC, nextSP⟩ := pop_same (afterCopy a) (afterCopy b) copied.pc copied.stack
    (bodyA.status.trans a.loop_status) (bodyB.status.trans b.loop_status)
  change (release a).pc = (release b).pc at nextPC
  change (release a).sp = (release b).sp at nextSP
  have exit : decodedEvents (restoreCode 96) (release a) = decodedEvents (restoreCode 96) (release b) := by
    rw [return_events a, return_events b, nextPC, nextSP, same.returnAddress]
  exact (exit_parts a).trans ((congrArg₂ List.append (congrArg₂ List.append output pop) exit).trans (exit_parts b).symm)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 1500000 in
theorem Invocation.public_trace {base : Word} {a b : Invocation base} (same : SamePublic a b) :
    a.trace = b.trace := by
  obtain ⟨opens, ready⟩ := opening_public same
  have beginA := entry_path a
  have beginB := entry_path b
  have loops := loop_public 256 a.loopStart b.loopStart (by decide) ready (fun _ => a.loop_begin_pc)
    (fun _ => a.initialized.initialized.index) a.initialized.ready b.initialized.ready a.start_status b.start_status
    (beginA.keeps_code a.code) (beginB.keeps_code b.code) (beginA.keeps_code a.child) (beginB.keeps_code b.child)
  have closes := closing_public same
  simp only [Invocation.trace, opens, loops, closes]

end Crypto.Secp256k1.ModPow.ARM64
