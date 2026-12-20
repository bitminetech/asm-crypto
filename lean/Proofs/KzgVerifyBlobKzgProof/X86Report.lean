import Proofs.KzgVerifyBlobKzgProof.X86Release
import Proofs.KzgVerifyBlobKzgProof.X86GateReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes)
def statusOp (r : Route) : Instr := ⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 r.toNat)), 5⟩

theorem status_effect (r : Route) (s : Cpu) (live : s.ms = none) :
    step (statusOp r) s = {s with regs := s.regs.set .rax (BitVec.ofNat 64 r.toNat), rip := s.rip + 5#64} := by
  rw [statusOp, step_mov_reg_imm .d .rax _ (show Live s from live)]
  cases r <;> rfl

def reportOffset (r : Route) : Nat := match r with
  | .accepted => 220
  | .tooSmall => 240
  | .commitment => 260
  | .proof => 280

theorem status_checked (fast : Bool) (r : Route) :
    checkFragment fast (reportOffset r) [statusOp r] = true := by
  cases fast <;> cases r <;> decide +kernel

def report (r : Route) (s : Cpu) :=
  {s with regs := s.regs.set .rax (BitVec.ofNat 64 r.toNat),rip := s.rip + 5#64}
def reportEvents (r : Route) (base : Val) : List Event :=
  [(base + BitVec.ofNat 64 (reportOffset r),statusOp r,[])]

theorem report_pc {base : Val} {s : Cpu} {r : Route}
    (pc : s.rip = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).rip = base + BitVec.ofNat 64 (Wrapper.epilogue r) := by
  change s.rip + 5#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  cases r <;> rfl

theorem report_replay {fast : Bool} {base : Val} {auth : Authority} (r : Route) (s : Cpu)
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

theorem report_return {fast : Bool} {base : Val} {ra rb : Authority} (r : Route) {a b s t : Cpu}
    (ps : s.rip = base + BitVec.ofNat 64 (reportOffset r))
    (pt : t.rip = base + BitVec.ofNat 64 (reportOffset r)) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (is : loaded (instructions fast) base s) (it : loaded (instructions fast) base t)
    (es : CodeAuthority (instructions fast) base ra) (et : CodeAuthority (instructions fast) base rb)
    (xs : Exit a (report r s)) (xt : Exit b (report r t))
    (gs : DataGrants ra finish (report r s)) (gt : DataGrants rb finish (report r t)) :
    ∃ events, events.length = 9 ∧ LinkedReplay (profileWrapperFamily fast base) ra s events
      (execute finish (report r s)) ∧ LinkedReplay (profileWrapperFamily fast base) rb t events
      (execute finish (report r t)) := by
  obtain ⟨e,left,right,len⟩ := Wrapper.profile_return_paired fast r _ _ (report_pc ps) (report_pc pt)
    is it es et xs.live xt.live xs.canonical xt.canonical
    (by simp (config := {decide := true}) [report,Regs.get_set_ne,stack]) gs gt
  exact ⟨_,by rw [List.length_append,len];rfl,
    (report_replay r s ps xs.live is es).append left,(report_replay r t pt xt.live it et).append right⟩

#print axioms status_effect
#print axioms status_checked
#print axioms report_pc
#print axioms report_replay
#print axioms report_return

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
