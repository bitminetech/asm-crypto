import Proofs.BlsFp6AddStandard.X86Run
import Proofs.BlsFp2AddStandard.X86Trace
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.BlsFp6AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations observations_append ctrAccesses push_public pop_public)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.HMACSHA256.X86_64 (saveRegister run_save_registers popInstruction)
open Crypto.BlsFp2Add.X86_64 (lea_reg)
open Crypto.BlsFp2AddStandard.X86_64 (entry_trace entry_pc enter_stack entered reloads)
open Crypto.BlsFpAdd.X86_64.Standard (EntryPublic entry_public entryInputAddr entryRightAddr entryResultAddr stackAddr)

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

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  leftBase : (left s).base = (left t).base
  rightBase : (right s).base = (right t).base
  outBase : (dst s).base = (dst t).base
  returnAddress : s.mem.readSize .q (outerLink s).base = t.mem.readSize .q (outerLink t).base

private theorem args_public (i : Fin 3) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (args (BitVec.ofNat 64 (offset i)) (width i)) s =
      observations (args (BitVec.ofNat 64 (offset i)) (width i)) t := by
  fin_cases i <;>
    simp (config := {decide := true}) [args, observations, ctrAccesses, lea_reg, liveS, liveT, pc, offset, width,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses]

private theorem stage_public {sha : Bool} {base : Val} {c d : Call sha base} {i s t}
    (l : Stage c i s) (r : Stage d i t) (a : Ready c i s) (b : Ready d i t)
    (same : SamePublic c.cpu d.cpu) : l.events = r.events := by
  have agreeing : Crypto.BlsFp2AddStandard.X86_64.SamePublic l.input.cpu r.input.cpu := by
    rw [l.placed, r.placed]
    refine ⟨by rw [a.stack, b.stack, same.stack], ?_, ?_, ?_, a.linkWord.trans b.linkWord.symm⟩
    · simp only [a.a,b.a,lane,Crypto.HMACSHA256.regionSlice,same.leftBase]
    · simp only [a.b,b.b,lane,Crypto.HMACSHA256.regionSlice,same.rightBase]
    · simp only [a.out,b.out,lane,Crypto.HMACSHA256.regionSlice,same.outBase]
  exact Crypto.BlsFp2AddStandard.X86_64.paired l.run r.run agreeing

theorem paired {sha : Bool} {base : Val} {c d : Call sha base}
    (l : Run c) (r : Run d) (same : SamePublic c.cpu d.cpu) : l.trace = r.trace := by
  have front : l.front = r.front := by
    rw [replay_observation l.entryReplay (by decide +kernel), replay_observation r.entryReplay (by decide +kernel)]
    exact entry_trace (c.pc.trans d.pc.symm) same.stack c.live d.live
  have call0 : callEvent sha 13 (entered c.cpu) = callEvent sha 13 (entered d.cpu) := by
    simp only [callEvent, entry_pc, c.pc, d.pc, enter_stack, same.stack]
  have lo := stage_public l.low r.low l.lowReady r.lowReady same
  obtain ⟨pc0L, sp0L, live0L⟩ := l.low.position l.lowReady
  obtain ⟨pc0R, sp0R, live0R⟩ := r.low.position r.lowReady
  have cross1 : l.cross1 = r.cross1 := by
    rw [replay_observation l.midReplay (by decide +kernel), replay_observation r.midReplay (by decide +kernel)]
    exact args_public 1 (pc0L.trans pc0R.symm) live0L live0R
  have call1 : callEvent sha 31 (argState 1 l.low.out) = callEvent sha 31 (argState 1 r.low.out) := by
    simp (config := {decide := true}) [callEvent,argState,pc0L,pc0R,sp0L,sp0R,same.stack,Regs.get_set_ne]
  have mid := stage_public l.mid r.mid l.midReady r.midReady same
  obtain ⟨pc1L, sp1L, live1L⟩ := l.mid.position l.midReady
  obtain ⟨pc1R, sp1R, live1R⟩ := r.mid.position r.midReady
  have cross2 : l.cross2 = r.cross2 := by
    rw [replay_observation l.highReplay (by decide +kernel), replay_observation r.highReplay (by decide +kernel)]
    exact args_public 2 (pc1L.trans pc1R.symm) live1L live1R
  have call2 : callEvent sha 58 (argState 2 l.mid.out) = callEvent sha 58 (argState 2 r.mid.out) := by
    simp (config := {decide := true}) [callEvent,argState,pc1L,pc1R,sp1L,sp1R,same.stack,Regs.get_set_ne]
    exact ⟨pc1L.trans pc1R.symm, sp1L.trans ((congrArg (· - 24#64) same.stack).trans sp1R.symm)⟩
  have hi := stage_public l.high r.high l.highReady r.highReady same
  obtain ⟨pc2L, sp2L, live2L⟩ := l.high.position l.highReady
  obtain ⟨pc2R, sp2R, live2R⟩ := r.high.position r.highReady
  have tail : l.tail = r.tail := by
    rw [replay_observation l.exitReplay (by decide +kernel), replay_observation r.exitReplay (by decide +kernel)]
    exact pop_public reloads (by decide +kernel) (pc2L.trans pc2R.symm)
      (by rw [sp2L,sp2R,same.stack]) live2L live2R
  unfold Run.trace
  rw [front,call0,lo,cross1,call1,mid,cross2,call2,hi,tail]

end Crypto.BlsFp6AddStandard.X86_64
