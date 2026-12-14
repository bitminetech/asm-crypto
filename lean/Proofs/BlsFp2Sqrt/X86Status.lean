import Proofs.BlsFp2Sqrt.X86RootStage
import Proofs.BlsFpSqrt.X86Return
import Proofs.BlsFp2Inverse.X86Return

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Inverse.X86_64 (cleared clear_effect)
open Crypto.BlsFpSqrt.X86_64 (setStatus reported report)

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def skipFailure : Instr := ⟨.jmp (.rel 5#64), 2⟩

theorem status_code : CodePacket 688 [zeroStatus,skipFailure] ∧ CodePacket 692 [setStatus 10#64] :=
  ⟨checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel),checked_packet (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)⟩

def statusTrace (base : Val) (yes : Bool) : List Event :=
  if yes then [(base+688#64,zeroStatus,[]),(base+690#64,skipFailure,[])]
  else [(base+692#64,setStatus 10#64,[])]

def releaseStatus (s : Cpu) (base : Val) (yes : Bool) : Cpu :=
  if yes then {(cleared s) with rip := base+697#64} else reported s 10#64

structure StatusReady {base : Val} (c : Invocation base) (s t : Cpu) : Prop where
  pc : t.rip = base+697#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  mem : t.mem = s.mem
  result : t.regs.get .rax = if accepted c.cpu then 0#64 else 10#64
  ctx : Context c t

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem status_stage {base : Val} {c : Invocation base} {before s : Cpu} (a : BeforeExit c before s) :
    let t := releaseStatus s base (accepted c.cpu)
    LinkedReplay (family base) c.authority s (statusTrace base (accepted c.cpu)) t ∧ StatusReady c s t := by
  cases yes : accepted c.cpu
  · have pc : s.rip = base+692#64 := a.pc.trans (if_neg (by simp [yes]))
    let t := reported s 10#64
    have ran : step (setStatus 10#64) s = t := report s _ a.live
    have grant := permitted_step c (show s.rip = base+BitVec.ofNat 64 692 from pc) a.live (i := setStatus 10#64) (data := []) rfl
      (by simp) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)
      (show AllowedPacket base c.authority 697 [] (step (setStatus 10#64) s) [] (step (setStatus 10#64) s) from ⟨rfl,rfl⟩)
    rw [pc,ran] at grant
    have path := wrapper_run c status_code.2 (loaded_wrapper_view (a.ctx.loaded .wrapper)) grant
    have stack : t.regs.get .rsp = s.regs.get .rsp := by simp [t,reported,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    have result : t.regs.get .rax = 10#64 := by
      change (s.regs.set .rax (Value.writeView .d (s.regs.get .rax) (Value.trunc .d 10#64))).get .rax = _
      rw [Regs.get_set_same]; rfl
    have rip : t.rip = base+697#64 := by change s.rip+5#64 = _; rw [pc,BitVec.add_assoc]; rfl
    exact ⟨path,rip,a.live,stack,rfl,by simpa only [yes, Bool.false_eq_true,if_false,if_true] using result,a.ctx.advance path⟩
  · have pc : s.rip = base+688#64 := a.pc.trans (if_pos yes)
    let p := cleared s
    let t := {p with rip := base+697#64}
    have clear : step zeroStatus s = p := clear_effect s a.live
    have atJump : p.rip = base+690#64 := by change s.rip+2#64 = _; rw [pc,BitVec.add_assoc]; rfl
    have target : p.rip+2#64+5#64 = base+697#64 := by rw [atJump]; simp only [BitVec.add_assoc]; rfl
    have alive : p.ms = none := a.live
    have jump : step skipFailure p = t := by
      rw [skipFailure,step_jmp_rel _ alive (by rw [target]; exact ((wrapper_rights c).code 697 (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)).1),target]
    have back := permitted_step c (show p.rip = base+BitVec.ofNat 64 690 from atJump) alive (i := skipFailure)
      (data := []) rfl (by simp) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel)
      (show AllowedPacket base c.authority 692 [] (step skipFailure p) [] t from ⟨jump.symm,rfl⟩)
    have grant := permitted_step c (show s.rip = base+BitVec.ofNat 64 688 from pc) a.live (i := zeroStatus)
      (data := []) rfl (by simp) (by first | decide +kernel | cases build with | mk adx => cases adx <;> decide +kernel) (clear.symm ▸ back)
    rw [pc,clear,atJump] at grant
    have path := wrapper_run c status_code.1 (loaded_wrapper_view (a.ctx.loaded .wrapper)) grant
    have stack : t.regs.get .rsp = s.regs.get .rsp := by simp [t,p,cleared,Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]
    have result : t.regs.get .rax = 0#64 := by change (s.regs.set .rax 0#64).get .rax = _; rw [Regs.get_set_same]
    exact ⟨path,rfl,a.live,stack,rfl,by simpa only [yes, Bool.false_eq_true,if_false,if_true] using result,a.ctx.advance path⟩

end Crypto.BlsFp2Sqrt.X86_64
