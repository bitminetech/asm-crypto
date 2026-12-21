import Proofs.KzgVerifyCellKzgProofBatch.RISCVRebaseRun

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.KzgValidateG1.RISCV64 (WrapperRun ScheduledStep Execution Event)
open Crypto.BlsKeyValidatePoint.RISCV64 (NativeRun)
open Crypto.Baseline (BorrowScope)
open Crypto.BlsClearCofactor.RISCV64 (Live Ambient)
variable {P Q : Addr → Prop} {env : MemorySchedule P} {actual : MemorySchedule Q}
  {tick i : Nat} {m n f k : Machine} {s t u x y : CPU}

open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.KzgValidateG1.RISCV64 (scopeAt CheckedRun)
open Crypto.BlsKeyValidatePoint.RISCV64 (restrictSchedule)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_inside key_outside)
open Crypto.Kzg.VerifyKzgProof.RISCV64.Point (allowed row)
open Crypto.BlsCoreVerify.RISCV64.Stages (Allowed)
variable {sc : BorrowScope} {base : Addr} {es : List Event}

noncomputable def callSchedule (env : Ambient sc) (tick : Nat) (live : Live sc m s x)
    (inc : Included (scopeAt base s) sc) :=
  restrictSchedule (enter env.schedule tick live.agree) inc.protectedAt

theorem point (env : Ambient sc) (tick : Nat) (live : Live sc m s x)
    (inc : Included (scopeAt base s) sc)
    (run : CheckedRun base s (callSchedule env tick live inc) (resumeRAM m s.mem) es n t)
    (changed : s.pc ≠ t.pc) :
    Execution env.schedule tick m x es n t ∧ Live sc n (keyAfter (scopeAt base s) s t) t ∧
      SystemRegistersAgree m n ∧ Allowed sc (es.map row) := by
  have tail : Tail (callSchedule env tick live inc) env.schedule tick :=
    fun j hj a => enter_tail env.schedule tick live.agree j hj a
  have sync : SameStep (callSchedule env tick live inc) env.schedule tick 0 (resumeRAM m s.mem) s m x := by
    have h := enter_step (m := m) env.schedule tick live.agree
    exact ⟨h.cpu,h.ram,h.system,h.past⟩
  have path := execute tail sync run.run changed
  have sys := sync.system.trans run.system
  refine ⟨path,⟨live.board.of_system sys,run.state,⟨rfl,rfl,?_⟩⟩,sys,allowed inc run.owned⟩
  intro p hp
  by_cases w : (scopeAt base s).exclusive p
  · exact key_inside s t p w
  · exact (key_outside s t p w).trans ((live.agree.memory p hp).trans
      (path.frame p hp (fun e he a ha writes => w ((run.owned e he a ha).2.1 p writes))).symm)

#print axioms point
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
