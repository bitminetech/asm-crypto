import Proofs.BlsFinalExponentiation.X86Capture

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState savedReg)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells)

variable [FeatureProfile] {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}

structure Before (c : Invocation base) (s : Cpu) (events : List Event) : Prop where
  path : Path c.cpu c.authority c.cpu events s
  pc : s.rip = c.cpu.rip + 463#64
  ready : ReturnReady c s
  placed : Placed c.cpu s c.authority
  outcome : Outcome (buffers c.cpu c.size) (byteView c.cpu.mem) (byteView s.mem) (s.regs.get .rax)
  outside : Outside c s

def headTrace (ops : List Instr) (s : Cpu) :=
  observations guardCode s ++ observations ops (guarded s)

theorem short_exit (c : Invocation base) (short : c.size < needed) :
    Before c (small c.cpu) (headTrace smallCode c.cpu) := by
  have h := small_effect c short
  have outside := c.initialOutside h.mem
  have first := guard_run c
  have second := small_run c short
  have last : Path c.cpu c.authority (guarded c.cpu)
      (observations smallCode (guarded c.cpu)) (small c.cpu) := by
    rw [← List.append_nil (observations _ _)]
    exact .wrapper second (.nil _)
  refine ⟨.wrapper first last,h.pc,⟨h.stack,h.live,outside.link,?_⟩,
    LinkedReplay.placed second (LinkedReplay.placed first c.placed),⟨?_,?_,?_⟩,outside⟩
  · intro p _
    rw [h.mem]
  · exact h.status.trans ((status_short_iff c.size).mpr short).symm
  · exact fun enough => False.elim (Nat.not_le.mpr short enough)
  · intro _ p hit
    rw [h.mem]
    apply byteView_cells
    apply c.pushed
    intro saved
    exact hit.elim (fun x => c.stackOutput _ ⟨c.save_inside p saved,x⟩)
      (fun x => c.stackWork _ ⟨c.save_inside p saved,x⟩)

theorem body_exit (c : Invocation base) (fit : needed ≤ c.size)
    (body : Complete c.cpu c.authority (c.cpu.regs.get .rsp - 56#64) c.layout (setup c.cpu) s events) :
    Before c s (headTrace setupCode c.cpu ++ events) := by
  have cap := setup_effect c fit
  have frame := body.frame.outside fit (c.initialOutside cap.mem)
  have path : Path c.cpu c.authority c.cpu (headTrace setupCode c.cpu ++ events) s := by
    rw [headTrace,List.append_assoc]
    exact .wrapper (guard_run c) (.wrapper (setup_run c fit) body.path)
  refine ⟨path,body.cursor.pc,⟨body.cursor.stack,body.cursor.live,frame.link,?_⟩,
    body.cursor.resources.placed,⟨?_,?_,?_⟩,frame⟩
  · intro p hit
    rw [body.frame.cells p (c.saveKept fit p hit),cap.mem]
  · exact (body.cursor.result rfl).trans ((status_ok_iff c.size).mpr fit).symm
  · intro _
    exact body.result.trans (congrArg reference cap.input)
  · exact fun short => False.elim ((Nat.not_lt.mpr fit) short)

structure NativeResult (c : Invocation base) (s : Cpu) : Prop where
  outcome : Outcome (buffers c.cpu c.size) (byteView c.cpu.mem) (byteView s.mem) (s.regs.get .rax)
  returns : s.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  live : s.ms = none
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState s = platformState c.cpu
  frame : Outside c s

theorem Before.finish (h : Before c s events) :
    Path c.cpu c.authority c.cpu (events ++ observations (returnCode 8#64 4) s) (finish s) ∧
    NativeResult c (finish s) := by
  have run := return_run_at c h.ready h.pc h.placed
  have path : Path c.cpu c.authority s (observations (returnCode 8#64 4) s) (X86_64.finish s) := by
    rw [← List.append_nil (observations _ _)]
    exact .wrapper run (.nil _)
  have all := h.path.append path
  have r := tail_effect c h.ready
  refine ⟨all,?_,r.pc,r.live,r.sp,r.saved,all.platform,?_⟩
  · rw [X86_64.finish,r.memory,r.status]
    exact h.outcome
  · intro p outside
    rw [X86_64.finish,r.memory]
    exact h.outside _ outside

end Crypto.BlsFinalExponentiation.X86_64
