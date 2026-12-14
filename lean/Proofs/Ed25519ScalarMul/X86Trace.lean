import Proofs.Ed25519ScalarMul.X86Path

namespace Crypto.Ed25519.ScalarMul.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots)
open Crypto.Kzg.FrMul.X86_64 (push_observe restore_observe)
open Crypto.P256.ModMul.X86_64 (InputValues PublicPointers pushCode restore writtenState computed_output written_pc)
open Crypto.Poly1305.X86_64 (move move_effect)
open Crypto.X86_64.LocalReplay (observe observe_append)

private theorem move_no_data (s : Cpu) (d r : GPR) :
    Crypto.Kzg.FrMul.X86_64.dataAccesses s (move d r) = some [] := rfl

private theorem status_no_data (s : Cpu) : Crypto.Kzg.FrMul.X86_64.dataAccesses s returnCode = some [] := rfl

private theorem movesTrace {s t : Cpu} (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = t.rip) :
    observe reorder s = observe reorder t := by
  simp [reorder, Crypto.Kzg.FrMul.X86_64.observe, move_no_data, move_effect, liveS, liveT, pc]

private theorem statusTrace {s t : Cpu} (pc : s.rip = t.rip) :
    observe [returnCode] s = observe [returnCode] t := by
  simp [Crypto.Kzg.FrMul.X86_64.observe, status_no_data, pc]

private theorem normalizedPC {s t : Cpu} (pc : s.rip = t.rip) : (reordered s).rip = (reordered t).rip := by
  simp [reordered, pc]

attribute [local irreducible] execute core writtenState

private theorem oldTraceParts (s : Cpu) :
    observe Crypto.P256.ModMul.X86_64.code s =
      observe pushCode s ++ observe core (execute pushCode s) ++ observe restore (writtenState s) := by
  rw [oldShape, observe_append, legacyWrite_eq, observe_append]

private theorem newTraceParts (s : Cpu) (live : s.ms = none) :
    observe code s = observe pushCode s ++ observe reorder (execute pushCode s) ++
      observe core (execute pushCode (reordered s)) ++ observe [returnCode] (writtenState (reordered s)) ++
      observe restore (X86.step returnCode (writtenState (reordered s))) := by
  have moved : execute reorder (execute pushCode s) = execute pushCode (reordered s) := by
    rw [reorder_effect _ (savedLiveAndPC s live).1, reorder_push s live]
  unfold code
  rw [observe_append, observe_append, run_append, write_eq _ live, executeReturnCode]
  unfold writeResult
  rw [observe_append, observe_append, run_append, moved]

variable [layout : ModulusLayout]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 2800000 in
theorem public_trace {base : Val} (s t : Invocation base)
    (same : PublicPointers (reordered s.cpu) (reordered t.cpu)) : observe code s.cpu = observe code t.cpu := by
  let ns := reordered s.cpu
  let nt := reordered t.cpu
  let ws := writtenState ns
  let wt := writtenState nt
  have entryPC : s.cpu.rip = t.cpu.rip := s.pc.trans t.pc.symm
  have sharedPC : ns.rip = nt.rip := normalizedPC entryPC
  have oldTrace := Crypto.P256.ModMul.X86_64.public_trace (base := ns.rip) rfl sharedPC.symm s.inputs t.inputs same
  have savedS := savedLiveAndPC s.cpu s.live
  have savedT := savedLiveAndPC t.cpu t.live
  obtain ⟨_, _, spS, liveS, _⟩ := computed_output ns s.inputs
  obtain ⟨_, _, spT, liveT, _⟩ := computed_output nt t.inputs
  have tracePC : ws.rip = wt.rip := by
    rw [show ws.rip = ns.rip + 945#64 from written_pc rfl liveS,
      show wt.rip = nt.rip + 945#64 from written_pc rfl liveT, sharedPC]
  have traceSP : ws.regs.get .rsp = wt.regs.get .rsp := by rw [spS, spT, same.stack]
  have beforeOld : observe pushCode ns = observe pushCode nt :=
    push_observe saveSlots s.inputs.live t.inputs.live sharedPC same.stack
  have lastOld : observe restore ws = observe restore wt :=
    restore_observe returnSlots liveS liveT tracePC traceSP noStackPop
  change observe Crypto.P256.ModMul.X86_64.code ns = observe Crypto.P256.ModMul.X86_64.code nt at oldTrace
  rw [oldTraceParts ns, oldTraceParts nt, beforeOld, lastOld] at oldTrace
  have main := List.append_cancel_left (List.append_cancel_right oldTrace)
  have before : observe pushCode s.cpu = observe pushCode t.cpu :=
    push_observe saveSlots s.live t.live entryPC same.stack
  have shift : observe reorder (execute pushCode s.cpu) = observe reorder (execute pushCode t.cpu) :=
    movesTrace savedS.1 savedT.1 (by rw [savedS.2, savedT.2, entryPC])
  have afterPC : (X86.step returnCode ws).rip = (X86.step returnCode wt).rip := by
    rw [success_effect ws liveS, success_effect wt liveT]
    exact congrArg (· + 2#64) tracePC
  have afterSP : (X86.step returnCode ws).regs.get .rsp = (X86.step returnCode wt).regs.get .rsp := by
    rw [success_effect ws liveS, success_effect wt liveT]
    exact traceSP
  have last : observe restore (X86.step returnCode ws) = observe restore (X86.step returnCode wt) := by
    apply restore_observe returnSlots (safe := noStackPop) _ _ afterPC afterSP
    · exact (successFrame ws liveS).2.2.1
    · exact (successFrame wt liveT).2.2.1
  have success := statusTrace tracePC
  rw [newTraceParts s.cpu s.live, newTraceParts t.cpu t.live]
  rw [before, shift, main, success, last]

end Crypto.Ed25519.ScalarMul.X86_64
