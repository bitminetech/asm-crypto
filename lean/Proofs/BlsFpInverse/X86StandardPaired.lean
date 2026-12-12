import Proofs.BlsFpInverse.X86StandardLinked
import Proofs.BlsFpInverse.X86StandardPublicEntry
import Proofs.BlsFpInverse.X86StandardTail
import Proofs.KzgFrInverse.X86ReturnSupport

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpSqrt.X86_64 (reported report setStatus)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Kzg.FrInverse.X86_64 (return_public)

private theorem front {fast : Bool} {base : Val} (c : Invocation fast base) :
    WrapperReplay fast base c.authority c.cpu
      (publicEvents entry c.cpu ++ [callEvents fast 0 (entered c.cpu)]) (powerEntry fast base c.cpu) := by
  have ready := prepare c.cpu c.active
  have enteredPath := replay_fragment_events (entry_span fast)
    (by simpa using c.pc) (c.loaded .inverse) (c.codeRights .inverse) (entry_grants c) ready.live
  have site : (entered c.cpu).rip = callAddress base 0 := by rw [ready.pc, c.pc]; rfl
  exact enteredPath.append (call_replay c 0 site ready.live c.canonicalPower
    (enteredPath.keeps_code (c.codeRights .inverse) (c.loaded .inverse)) ready.stack)

private theorem events_length (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [publicEvents, List.length_cons, ih]

private theorem front_count (fast : Bool) (s : Cpu) :
    (publicEvents entry s ++ [callEvents fast 0 (entered s)]).length = 16 := by
  rw [List.length_append, events_length]
  change entry.length + 1 = 16
  decide +kernel

private theorem finish_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (left : s.ms = none) (right : t.ms = none) :
    publicEvents finish s = publicEvents finish t := by
  have tail := return_public 8#64 (s := reported s 0) (t := reported t 0)
    left right (by simp only [reported, pc])
    (by simp (config := {decide := true}) [reported, Regs.get_set_ne, sp])
  change (s.rip, setStatus 0, []) :: publicEvents (returnCode 8#64 4) (step (setStatus 0) s) =
    (t.rip, setStatus 0, []) :: publicEvents (returnCode 8#64 4) (step (setStatus 0) t)
  rw [report s 0 left, report t 0 right, pc, tail]

def instructionBound : Nat := 500000 + 25

theorem paired {fast : Bool} {base : Val} {c d : Invocation fast base} (same : SamePublic c d) :
    ∃ outS outT trace, trace.length ≤ instructionBound ∧
      Native c c.cpu trace outS ∧ Native d d.cpu trace outT ∧
      SerialResult c outS ∧ SerialResult d outT := by
  have preparedS := prepare c.cpu c.active
  have preparedT := prepare d.cpu d.active
  have beforeC := front c
  have beforeD := front d
  have call := call_public fast 0 (s := entered c.cpu) (t := entered d.cpu)
    (by rw [preparedS.pc, preparedT.pc, c.pc, d.pc])
    (by rw [preparedS.stack, preparedT.stack, same.stack])
  have frontSame : publicEvents entry c.cpu ++ [callEvents fast 0 (entered c.cpu)] =
      publicEvents entry d.cpu ++ [callEvents fast 0 (entered d.cpu)] :=
    congrArg₂ List.append (entry_public same) (congrArg List.singleton call)
  rw [← frontSame] at beforeD
  have childPair : ∃ s t events, events.length ≤ 500000 ∧
      Crypto.BlsFpPow.X86_64.Standard.Native fast (powAt fast base) (powerAuthority c)
        (powerEntry fast base c.cpu) events s ∧
      Crypto.BlsFpPow.X86_64.Standard.Native fast (powAt fast base) (powerAuthority d)
        (powerEntry fast base d.cpu) events t ∧
      Crypto.BlsFpPow.X86_64.Standard.Result (powerInvocation c beforeC) s ∧
      Crypto.BlsFpPow.X86_64.Standard.Result (powerInvocation d beforeD) t := by
    cases fast with
    | false => exact Crypto.BlsFpPow.X86_64.Standard.StandardCall.paired (child_public same beforeC beforeD)
    | true => exact Crypto.BlsFpPow.X86_64.Standard.ADX.paired (child_public same beforeC beforeD)
  obtain ⟨s, t, power, bound, powerS, powerT, factsS, factsT⟩ := childPair
  have valueS := powered_value c beforeC powerS factsS
  have valueT := powered_value d beforeD powerT factsT
  have code (q : Invocation fast base) {u : Cpu} {ev : List Event}
      (earlier : WrapperReplay fast base q.authority q.cpu
        (publicEvents entry c.cpu ++ [callEvents fast 0 (entered c.cpu)]) (powerEntry fast base q.cpu))
      (step : Crypto.BlsFpPow.X86_64.Standard.Native fast (powAt fast base) (powerAuthority q) (powerEntry fast base q.cpu) ev u) :
      Crypto.X86_64.FieldReplay.loaded (instructions fast) base u := by
    intro j valid
    let p := base + BitVec.ofNat 64 j
    have rights := (q.codeRights .inverse).code j valid
    have away : ¬q.authority.writable p := (q.codeRights .inverse).separate p rights.2
    have held : ¬(powerAuthority q).writable p := fun w => away w.1
    have start := earlier.keeps_code (q.codeRights .inverse) (q.loaded .inverse)
    exact (congrArg UInt8.ofBitVec (step.keeps_unwritable p held)).trans (start j valid)
  have endS := tail_replay valueS (code c beforeC powerS)
  have endT := tail_replay valueT (code d beforeD powerT)
  have sameExit := finish_public (valueS.pc.trans valueT.pc.symm)
    (by rw [valueS.stack, valueT.stack, same.stack]) valueS.live valueT.live
  rw [← sameExit] at endT
  refine ⟨_, _, _, ?_, .wrapper beforeC (.power powerS (.wrapper endS (.done _))),
    .wrapper beforeD (.power powerT (.wrapper endT (.done _))), serial_result valueS, serial_result valueT⟩
  rw [List.length_append, front_count, List.length_append, List.append_nil, events_length, instructionBound]
  have count : finish.length = 9 := by decide +kernel
  rw [count]
  omega

end Crypto.BlsFpInverse.X86_64.Standard
