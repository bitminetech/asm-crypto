import Proofs.BlsFastAggregateVerifyCached.X86Release
import Proofs.BlsFastAggregateVerifyCached.X86HeaderReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes)
def statusOp (r : Bool) : Instr := ⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 r.toNat)), 5⟩

theorem status_effect (r : Bool) (s : Cpu) (live : s.ms = none) :
    step (statusOp r) s = {s with regs := s.regs.set .rax (BitVec.ofNat 64 r.toNat), rip := s.rip + 5#64} := by
  rw [statusOp, step_mov_reg_imm .d .rax _ (show Live s from live)]
  cases r <;> rfl

def reportOffset (r : Bool) : Nat := if r then 1029 else 1006

def nextOffset (r : Bool) : Nat := if r then 1034 else 1011

theorem status_checked (fast : Bool) (r : Bool) :
    checkFragment fast (reportOffset r) [statusOp r] = true := by
  cases fast <;> cases r <;> decide +kernel

def report (r : Bool) (s : Cpu) :=
  {s with regs := s.regs.set .rax (BitVec.ofNat 64 r.toNat),rip := s.rip + 5#64}
def reportEvents (r : Bool) (base : Val) : List Event :=
  [(base + BitVec.ofNat 64 (reportOffset r),statusOp r,[])]

theorem report_pc {base : Val} {s : Cpu} {r : Bool}
    (pc : s.rip = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).rip = base + BitVec.ofNat 64 (nextOffset r) := by
  change s.rip + 5#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  cases r <;> rfl

theorem report_replay {fast : Bool} {base : Val} {auth : Authority} (r : Bool) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (reportOffset r)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth) :
    LinkedReplay (profileWrapperFamily fast base) auth s (reportEvents r base) (report r s) := by
  have ok : execute [statusOp r] s = report r s := status_effect r s live
  have data : DataGrants auth [statusOp r] s := ⟨⟨[],rfl,by simp⟩,True.intro⟩
  obtain ⟨ev,run⟩ := wrapper_replay_image (status_checked fast r) pc image code data
    (by rw [ok]; exact live)
  have trace : ev = [(s.rip,statusOp r,[])] := by rw [replay_observes run];rfl
  rw [ok,trace,pc] at run
  exact profile_wrapper_linked run


def back : Instr := ⟨.jmp (.rel (-25)),2⟩

theorem jump_checked (fast : Bool) : checkFragment fast 1034 [back] = true := by
  cases fast <;> decide +kernel

theorem short_replay {fast : Bool} {base : Val} {auth : Authority} (s : Cpu)
    (pc : s.rip = base + 1034#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth)
    (target : canonical (base+1011#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) auth s [(base+1034#64,back,[])]
      {s with rip := base+1011#64} := by
  have data : DataGrants auth [back] s := ⟨⟨[],rfl,by simp⟩,trivial⟩
  have dest : s.rip + 2#64 + (-25#64) = base + 1011#64 := by rw [pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  have ok : execute [back] s = {s with rip := base + 1011#64} := by
    simp only [execute,List.foldl_cons,List.foldl_nil,back]
    rw [step_jmp_rel _ (by exact live) (by
      change canonical (s.rip + 2#64 + (-25#64)) = true
      rwa [dest])]
    exact congrArg (fun addr => {s with rip := addr}) dest
  obtain ⟨ev,run⟩ := wrapper_replay_image (jump_checked fast) pc image code data
    (by rw [ok]; exact live)
  have trace : ev = [(s.rip,back,[])] := by rw [replay_observes run];rfl
  rw [ok,trace,pc] at run
  exact profile_wrapper_linked run

#print axioms status_effect
#print axioms status_checked
#print axioms report_pc
#print axioms report_replay
#print axioms jump_checked
#print axioms short_replay

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
