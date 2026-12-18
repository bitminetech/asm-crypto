import Proofs.BlsHashToG2.X86Short
import Proofs.BlsHashToG2.X86HeaderReplay

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority replay_observes)
open Wrapper (reportOffset returnOffset)

def report (r : Report) (s : Cpu) :=
  {s with regs := s.regs.set .rax (BitVec.ofNat 64 r.value),rip := s.rip + 5#64}
def reportEvents (r : Report) (base : Val) : List Event :=
  [(base + BitVec.ofNat 64 (reportOffset r),statusOp r,[])]

theorem report_pc {base : Val} {s : Cpu} {r : Report}
    (pc : s.rip = base + BitVec.ofNat 64 (reportOffset r)) :
    (report r s).rip = base + BitVec.ofNat 64 (returnOffset r) := by
  change s.rip + 5#64 = _
  rw [pc,BitVec.add_assoc,← BitVec.ofNat_add]
  rfl

theorem report_replay {fast : Bool} {base : Val} {auth : Authority} (r : Report) (s : Cpu)
    (pc : s.rip = base + BitVec.ofNat 64 (reportOffset r)) (live : s.ms = none)
    (image : loaded (instructions fast) base s) (code : CodeAuthority (instructions fast) base auth) :
    LinkedReplay (profileWrapperFamily fast base) auth s (reportEvents r base) (report r s) := by
  have ok : execute [statusOp r] s = report r s := status_effect r s live
  have data : DataGrants auth [statusOp r] s := ⟨⟨[],rfl,by simp⟩,True.intro⟩
  obtain ⟨ev,run⟩ := wrapper_replay_image (Wrapper.status_checked fast r) pc image code data
    (by rw [ok]; exact live)
  have trace : ev = [(s.rip,statusOp r,[])] := by rw [replay_observes run];rfl
  rw [ok,trace,pc] at run
  exact profile_wrapper_linked run

theorem report_return {fast : Bool} {base : Val} {ra rb : Authority} (r : Report) {a b s t : Cpu}
    (ps : s.rip = base + BitVec.ofNat 64 (reportOffset r))
    (pt : t.rip = base + BitVec.ofNat 64 (reportOffset r)) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (is : loaded (instructions fast) base s) (it : loaded (instructions fast) base t)
    (es : CodeAuthority (instructions fast) base ra) (et : CodeAuthority (instructions fast) base rb)
    (xs : Exit a (report r s)) (xt : Exit b (report r t))
    (gs : DataGrants ra finish (report r s)) (gt : DataGrants rb finish (report r t)) :
    ∃ events, events.length = 9 ∧ LinkedReplay (profileWrapperFamily fast base) ra s events
      (execute finish (report r s)) ∧ LinkedReplay (profileWrapperFamily fast base) rb t events
      (execute finish (report r t)) := by
  obtain ⟨e,left,right,len⟩ := Wrapper.profile_return_paired r fast _ _ (report_pc ps) (report_pc pt)
    is it es et xs.live xt.live xs.canonical xt.canonical
    (by simp (config := {decide := true}) [report,Regs.get_set_ne,stack]) gs gt
  exact ⟨_,by rw [List.length_append,len];rfl,
    (report_replay r s ps xs.live is es).append left,(report_replay r t pt xt.live it et).append right⟩

#print axioms report_pc
#print axioms report_replay
#print axioms report_return

end Crypto.BlsHashToG2.X86_64.Stages
