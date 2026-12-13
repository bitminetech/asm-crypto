import Proofs.ChaCha20.ARM64XorReplay
import Proofs.ChaCha20.ARM64CopyTrace

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported

structure SameStreamState (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  key : streamKey s = streamKey t
  nonce : streamNonce s = streamNonce t
  source : sourceBase s = sourceBase t
  target : targetBase s = targetBase t
  count : s.readReg64 .x24 = t.readReg64 .x24

def noOperandObservation (i : Arm64.Instr) : Bool :=
  ordinaryObservationForm i && sequentialInstruction i && (accessRegisters i).all (fun r => decide (r = .sp))

theorem straight_observations {base : Address} {s t out other : Arm64.State}
    {code : List Arm64.Instr} {a b : List InstructionObservation}
    (left : Replay base s code a out) (right : Replay base t code b other)
    (known : code.all noOperandObservation = true) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    a = b ∧ out.pc = other.pc ∧ out.sp = other.sp := by
  induction left generalizing t other b with
  | nil => cases right; exact ⟨rfl, pc, sp⟩
  | @step s out i tail obs _ _ rest ih =>
    cases right with
    | step _ _ next =>
      simp only [List.all_cons, noOperandObservation, Bool.and_eq_true] at known
      have inputs : RegistersAgree (accessRegisters i) s t := by
        intro r hr
        have onlySP := List.all_eq_true.mp known.1.2 r hr
        have sameReg : r = .sp := of_decide_eq_true onlySP
        subst r
        exact sp
      have flow : ControlAgree i s t := by
        have sequence := known.1.1.2
        cases i <;> simp_all [sequentialInstruction, ControlAgree]
      have same := ordinary_observation_eq i s t known.1.1.1 pc sp inputs flow rest.running next.running
      obtain ⟨eq, finishPC, finishSP⟩ := ih next known.2
        (congrArg InstructionObservation.nextPC same) (congrArg InstructionObservation.nextSP same)
      exact ⟨congrArg₂ List.cons same eq, finishPC, finishSP⟩

private theorem branch_link_observation {s t : Arm64.State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    instructionObservation callBlock s = instructionObservation callBlock t := by
  change (⟨s.pc, (execute callBlock s).pc, s.sp, (execute callBlock s).sp, dataAccesses callBlock s⟩ : InstructionObservation) =
    ⟨t.pc, (execute callBlock t).pc, t.sp, (execute callBlock t).sp, dataAccesses callBlock t⟩
  rw [enter_block, enter_block]
  simp [callBlock, dataAccesses, Arm64.State.setPC, Arm64.State.writeReg64, pc, sp]

private theorem prepared_address_values (s : Arm64.State) (entry : IterationBlockEntry s) :
    (prepareBlock s).sp = s.sp ∧ key (prepareBlock s) = streamKey s ∧
    nonce (prepareBlock s) = streamNonce s ∧ destination (prepareBlock s) = s.sp ∧
    counterPtr (prepareBlock s) = s.sp + 64#64 ∧
    (prepareBlock s).readReg64 .lr = s.pc + 24#64 := by
  rw [prepareBlock, block_args_effect _ entry.aligned entry.counterWrite, enter_block]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    first
    | rfl
    | simp (config := { decide := true }) [installBlockArgs, key, nonce, destination, streamKey,
        streamNonce, Arm64.State.readReg32, Arm64.State.writeReg32, Arm64.Reg.x0, Arm64.Reg.x1,
        Arm64.Reg.x2, Arm64.Reg.x3, Arm64.Reg.lr, BitVec.add_assoc]

private theorem prepared_addresses (s t : Arm64.State) (a : IterationBlockEntry s) (b : IterationBlockEntry t)
    (same : SameStreamState s t) :
    SameBlockAddresses (prepareBlock s) (prepareBlock t) := by
  obtain ⟨sp, k, n, d, ctr, lr⟩ := prepared_address_values s a
  obtain ⟨sp', k', n', d', ctr', lr'⟩ := prepared_address_values t b
  exact ⟨sp.trans (same.stack.trans sp'.symm), k.trans (same.key.trans k'.symm),
    ctr.trans ((congrArg (· + 64#64) same.stack).trans ctr'.symm),
    n.trans (same.nonce.trans n'.symm), d.trans (same.stack.trans d'.symm),
    lr.trans ((congrArg (· + 24#64) same.pc).trans lr'.symm)⟩

private theorem block_position {base : Address} {s : Arm64.State}
    (entry : IterationBlockEntry s) (pc : s.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x3c)) : (prepareBlock s).pc = base := by
  apply (block_target (runDecoded blockArgs s) ?_).1
  rw [block_args_effect _ entry.aligned entry.counterWrite]
  change s.pc + 20#64 = _
  rw [pc]
  simp [xorBodyOffset, xorOffset, blockCallSite, BitVec.add_assoc]

private theorem bl_memory (s : Arm64.State) : (execute callBlock s).mem = s.mem := by
  rw [enter_block]
  cases s
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem nested_public_trace {base : Address} {s t : Arm64.State} {obsS obsT : List InstructionObservation}
    (same : SameStreamState s t) (left : IterationBlockEntry s) (right : IterationBlockEntry t)
    (pc : s.pc = base + BitVec.ofNat 64 (xorBodyOffset + 0x3c))
    (loaded : (program base).CodeLoaded s.mem)
    (one : Replay base s (blockArgs ++ [callBlock] ++ blockPath) obsS (runIterationBlock s))
    (two : Replay base t (blockArgs ++ [callBlock] ++ blockPath) obsT (runIterationBlock t)) :
    obsS = obsT := by
  rw [List.append_assoc] at one two
  obtain ⟨argsA, frontierA, firstA, preA, restA⟩ := one.split blockArgs
  obtain ⟨argsB, frontierB, firstB, preB, restB⟩ := two.split blockArgs
  obtain ⟨obs, launch, stack⟩ := straight_observations preA preB (by decide +kernel) same.pc same.stack
  cases restA with
  | step _ _ blockA =>
    cases restB with
    | step _ _ blockB =>
      have opened : (program base).CodeLoaded (prepareBlock s).mem := by
        unfold prepareBlock
        rw [bl_memory]
        exact preA.loaded_after (fragment_permitted xor_fragments.2.2.1) loaded
      have trace := block_public_trace (prepareBlock s) (prepareBlock t)
        (iteration_block_entry s left) (iteration_block_entry t right)
        (prepared_addresses s t left right same) (block_position left pc) (block_position right (by rw [← same.pc]; exact pc))
        opened blockA blockB
      rw [firstA, firstB, obs, branch_link_observation launch stack, trace]

end Crypto.ChaCha20.ARM64
