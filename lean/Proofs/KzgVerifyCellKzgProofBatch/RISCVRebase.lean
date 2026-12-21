import Proofs.KzgVerifyCellKzgProofBatch.RISCVPointWrites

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

/-- At call entry the parent and callee may have different views outside the
borrow. The first Sail retirement observes precisely the caller's resumed RAM. -/
structure SameStep (env : MemorySchedule P) (actual : MemorySchedule Q) (tick i : Nat)
    (m : Machine) (s : CPU) (k : Machine) (x : CPU) : Prop where
  cpu : s.write (env.advance i s) = x.write (actual.advance (tick + i) x)
  ram : resumeRAM m (env.advance i s) = resumeRAM k (actual.advance (tick + i) x)
  system : SystemRegistersAgree k m
  past : 0 < i → m = k ∧ s = x

def Tail (env : MemorySchedule P) (actual : MemorySchedule Q) (tick : Nat) :=
  ∀ j, 0 < j → ∀ a, env.advance j a = actual.advance (tick + j) a

theorem Tail.next (h : Tail env actual tick) (m : Machine) (s : CPU) (i : Nat) :
    SameStep env actual tick (i+1) m s m s :=
  ⟨by rw [h _ (Nat.succ_pos _) s],by rw [h _ (Nat.succ_pos _) s],
    fun _ _ => rfl,fun _ => ⟨rfl,rfl⟩⟩

noncomputable def enter (actual : MemorySchedule Q) (tick : Nat)
    (agree : BorrowAgreement Q s x) : MemorySchedule Q := by
  classical
  refine ⟨fun i a => actual.advance (tick + i) (if i = 0 ∧ a = s then x else a),?_⟩
  intro i a p hit
  dsimp only
  split
  · next h =>
      rw [h.2]
      exact (agree.memory p hit).trans (actual.preserves _ _ _ hit)
  · exact actual.preserves _ _ _ hit

theorem enter_tail (actual : MemorySchedule Q) (tick : Nat) (agree : BorrowAgreement Q s x) :
    Tail (enter actual tick agree) actual tick := by
  intro j hj a
  simp [enter,Nat.ne_of_gt hj]

theorem enter_step (actual : MemorySchedule Q) (tick : Nat) (agree : BorrowAgreement Q s x) :
    SameStep (enter actual tick agree) actual tick 0 (resumeRAM m s.mem) s m x := by
  have first : (enter actual tick agree).advance 0 s = actual.advance (tick + 0) x := by simp [enter]
  refine ⟨?_,?_,fun _ _ => rfl,fun h => absurd h (Nat.lt_irrefl _)⟩
  · rw [first]
    have pc := agree.pc
    have regs := agree.registers
    cases s
    cases x
    simp only at pc regs
    simp only [CPU.write,pc,regs]
  · rw [first]
    rfl

theorem serialState (agree : BorrowAgreement Q s x) (state : StateAgrees m x) :
    StateAgrees (resumeRAM m s.mem) s := by
  have reg : RegistersAgree m s :=
    ⟨by rw [agree.pc]; exact state.regs.pc,
     fun r => by rw [CPU.reg,agree.registers];exact state.regs.gprs r⟩
  exact resumeRAM_registers m s s.mem reg

#print axioms Tail.next
#print axioms enter_tail
#print axioms enter_step
#print axioms serialState
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
