import Proofs.BlsFp2MulNrStandard.X86Run
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp2MulNrStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses push_public pop_public)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers popInstruction)
open Crypto.BlsFp2Add.X86_64 (move move_effect lea_reg)
open Crypto.BlsFpSub.X86_64.Standard (EntryPublic entry_public entryInputAddr entryRightAddr entryResultAddr stackAddr)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private def scalarWrapper (i : Instr) : Bool :=
  match i.op with
  | .bin .. | .lea .. | .mov .. | .push .. | .pop .. | .ret => true
  | _ => false

private theorem wrapper_accesses (s : Cpu) (i : Instr) (wrapper : scalarWrapper i = true) :
    Crypto.P256.ModAdd.X86_64.dataAccesses s i = ctrAccesses s i := by
  cases i with | mk op len =>
    cases op <;> simp [scalarWrapper] at wrapper
    all_goals rfl

private theorem replay_observation {s out : Cpu} {base : Val} {a : Authority}
    {bytes : List (Array UInt8)} {ops : List Instr} {e : List Event}
    (run : Replay bytes base a s ops e out) (wrapper : ops.all scalarWrapper = true) :
    e = observations ops s := by
  induction run with
  | nil => rfl
  | @step s _ i tail events data _ _ _ seen _ _ ih =>
    simp only [List.all_cons, Bool.and_eq_true] at wrapper
    rw [wrapper_accesses s i wrapper.1] at seen
    simp only [observations, seen, Option.getD_some, ih wrapper.2]

private theorem args_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations args s = observations args t := by
  simp (config := {decide := true}) [args, observations, ctrAccesses, lea_reg, liveS, liveT, pc,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem remember_public {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations keepPointers s = observations keepPointers t := by
  have noMove (u : Cpu) (dst src : GPR) : ctrAccesses u (move dst src) = some [] := rfl
  have noLea (u : Cpu) : ctrAccesses u ⟨.lea .q .rbp (fromReg .rdi 48#64), 4⟩ = some [] := rfl
  simp (config := {decide := true}) [keepPointers, observations, noMove, noLea,
    move_effect, lea_reg, liveS, liveT, pc]

theorem entry_trace {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (hs : s.ms = none) (ht : t.ms = none) :
    observations enter s = observations enter t := by
  let save : List Instr := spills.map fun (r, n) => ⟨.push .q (.reg r), n⟩
  have effect (u : Cpu) (live : u.ms = none) : execute save u = spills.foldl saveRegister u := by
    exact run_save_registers _ _ live
  change observations (save ++ keepPointers) s = observations (save ++ keepPointers) t
  rw [observations_append, observations_append, push_public spills pc sp hs ht, effect _ hs, effect _ ht]
  exact congrArg (fun trace => observations save t ++ trace)
    (remember_public (by simp [spills, saveRegister, pc]) hs ht)

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  leftBase : (left s).base = (left t).base
  outBase : (dst s).base = (dst t).base
  returnAddress : s.mem.readSize .q (outerLink s).base = t.mem.readSize .q (outerLink t).base

theorem ready_public {sha : Bool} {base : Val} {c d : Call sha base} {hi : Bool} {s t : Cpu}
    (r : Ready c hi s) (q : Ready d hi t) (same : SamePublic c.cpu d.cpu) :
    EntryPublic s t := by
  refine ⟨r.pc.trans q.pc.symm, ?_, ?_, ?_, ?_⟩
  · change entryInputAddr s = entryInputAddr t
    simp only [r.a, q.a, lane, Crypto.HMACSHA256.regionSlice, same.leftBase]
  · change entryRightAddr s = entryRightAddr t
    simp only [r.b, q.b, lane, Crypto.HMACSHA256.regionSlice, same.leftBase]
  · change entryResultAddr s = entryResultAddr t
    simp only [r.out, q.out, lane, Crypto.HMACSHA256.regionSlice, same.outBase]
  · change stackAddr s = stackAddr t
    simp only [r.stack, q.stack, frame, same.stack]

theorem add_ready_public {sha : Bool} {base : Val} {c d : Call sha base} {hi : Bool} {s t : Cpu}
    (r : Ready c hi s) (q : Ready d hi t) (same : SamePublic c.cpu d.cpu) :
    Crypto.BlsFpAdd.X86_64.Standard.EntryPublic s t := by
  refine ⟨r.pc.trans q.pc.symm, ?_, ?_, ?_, ?_⟩
  · change entryInputAddr s = entryInputAddr t
    simp only [r.a, q.a, lane, Crypto.HMACSHA256.regionSlice, same.leftBase]
  · change entryRightAddr s = entryRightAddr t
    simp only [r.b, q.b, lane, Crypto.HMACSHA256.regionSlice, same.leftBase]
  · change entryResultAddr s = entryResultAddr t
    simp only [r.out, q.out, lane, Crypto.HMACSHA256.regionSlice, same.outBase]
  · change stackAddr s = stackAddr t
    simp only [r.stack, q.stack, frame, same.stack]

attribute [local irreducible] lowDone highDone

theorem paired {sha : Bool} {base : Val} {c d : Call sha base}
    {head low middle high tail head' low' middle' high' tail' : List Event}
    (r : Run c head low middle high tail) (q : Run d head' low' middle' high' tail')
    (same : SamePublic c.cpu d.cpu) :
    (((((head ++ [callEvent sha false (entered c.cpu)]) ++ low) ++ middle) ++
      [callEvent sha true (upperPrep sha base c.cpu)]) ++ high) ++ tail =
    (((((head' ++ [callEvent sha false (entered d.cpu)]) ++ low') ++ middle') ++
      [callEvent sha true (upperPrep sha base d.cpu)]) ++ high') ++ tail' := by
  have beginEq := entry_trace (c.pc.trans d.pc.symm) same.stack c.live d.live
  have beforeEq : head = head' := by
    rw [replay_observation r.entryReplay (by decide +kernel), replay_observation q.entryReplay (by decide +kernel)]
    exact beginEq
  have branch0 : callEvent sha false (entered c.cpu) = callEvent sha false (entered d.cpu) := by
    simp only [callEvent, entry_pc, c.pc, d.pc, enter_stack, same.stack]
  have lowEq := entry_public r.lowReplay q.lowReplay r.lowReady.live q.lowReady.live
    (ready_public r.lowReady q.lowReady same) r.lowReady.pc
  obtain ⟨rc0, rs0⟩ := low_return r.lowReady r.lowResult
  obtain ⟨qc0, qs0⟩ := low_return q.lowReady q.lowResult
  have middleEq : middle = middle' := by
    rw [replay_observation r.upperReplay (by decide +kernel), replay_observation q.upperReplay (by decide +kernel)]
    exact args_public (rc0.trans qc0.symm) r.lowResult.live q.lowResult.live
  have branch1 : callEvent sha true (upperPrep sha base c.cpu) = callEvent sha true (upperPrep sha base d.cpu) := by
    simp (config := {decide := true}) [callEvent, upperPrep, withArguments, rc0, qc0, rs0, qs0, same.stack,
      Regs.get_set_ne]
  have highEq := Crypto.BlsFpAdd.X86_64.Standard.entry_public r.highReplay q.highReplay r.highReady.live q.highReady.live
    (add_ready_public r.highReady q.highReady same) r.highReady.pc
  obtain ⟨rc1, rs1⟩ := high_return r.highReady r.highResult
  obtain ⟨qc1, qs1⟩ := high_return q.highReady q.highResult
  have tailEq : tail = tail' := by
    rw [replay_observation r.tailReplay (by decide +kernel), replay_observation q.tailReplay (by decide +kernel)]
    exact pop_public reloads (by decide +kernel) (rc1.trans qc1.symm)
      (by rw [rs1, qs1, same.stack]) r.highResult.live q.highResult.live
  rw [beforeEq, branch0, lowEq, middleEq, branch1, highEq, tailEq]

end Crypto.BlsFp2MulNrStandard.X86_64
