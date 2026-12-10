import Proofs.BlsG1InSubgroup.RISCVWrapperPublic
import Proofs.BlsG1Double.RISCVLoopPath

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_put reg_advance memory_advance MemorySchedule BorrowAgreement memoryEvent)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (scalar execute CodeGrants)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.P256.ModAdd.RISCV64.Linked (Loaded SailRun)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScheduledCode RAMWindow ScalarBoard)
open Crypto.BlsG1Double.RISCV64 (loop testCycle scan_loop test_grants ReadWindow)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

theorem probe_setup_grants (probe : Probe) (s : CPU) :
    DataGrants (probe.args.map .core) s := by
  cases probe <;> exact ⟨rfl,rfl,rfl,True.intro⟩

theorem probe_grants (probe : Probe) {s : CPU} (window : ReadWindow ⟨probe.address s,48⟩ s.mem) :
    ∀ i < 6, DataGrants (testCycle.map .core) (loop testCycle i (execute probe.args s)) := by
  intro i bound
  let ready := execute probe.args s
  have setup := probe.setup s
  have step := (scan_loop ready setup.count i (by omega)).1
  apply test_grants
  have cursor : ready.reg 29#5 = probe.address s := setup.cursor
  rw [step.cursor, step.memory, cursor, show ready.mem = s.mem from setup.memory]
  exact window (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)

theorem compare_cycle_grants (s : CPU)
    (left : (Access.read (s.reg 29#5) .double).permitted s.mem = true)
    (right : (Access.read (s.reg 30#5) .double).permitted s.mem = true) :
    DataGrants (compareCycle.map .core) s := by
  simp [compareCycle, DataGrants, scalar, Op.accesses, Op.step,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    memory_advance, reg_advance, reg_put, left, right]

theorem compare_grants {s : CPU} (count : s.reg 7#5 = 6#64)
    (left : ReadWindow ⟨s.reg 29#5,48⟩ s.mem) (right : ReadWindow ⟨s.reg 30#5,48⟩ s.mem) :
    ∀ i < 6, DataGrants (compareCycle.map .core) (loop compareCycle i s) := by
  intro i fits
  have here := compare_loop s count i (by omega)
  apply compare_cycle_grants
  · rw [here.first,here.mem]
    exact left (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  · rw [here.second,here.mem]
    exact right (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)

theorem Probe.retire {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s actual : CPU} {machine : Machine} (probe : Probe)
    (pc : s.pc = base + BitVec.ofNat 64 probe.start)
    (image : Loaded riscvInstructions base s.mem) (code : CodeGrants riscvInstructions base s)
    (window : ReadWindow ⟨probe.address s,48⟩ s.mem)
    (agreement : BorrowAgreement scope.protected s actual)
    (permissions : ScopedPermissions scope s.mem)
    (placed : ScheduledCode env riscvInstructions base actual)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    let events := observations (probe.args.map .core) s ++ loopObservations testCycle (execute probe.args s) 6
    ∃ final out, SailRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (probe.scanned s) out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have path := probe.replay pc image code (probe_setup_grants probe s) (probe_grants probe window)
  exact retire_wrapper_replay path agreement permissions placed ram board state

theorem retire_compare {base : Addr} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {s actual : CPU} {machine : Machine}
    (pc : s.pc = base + 192#64) (count : s.reg 7#5 = 6#64)
    (image : Loaded riscvInstructions base s.mem) (code : CodeGrants riscvInstructions base s)
    (left : ReadWindow ⟨s.reg 29#5,48⟩ s.mem) (right : ReadWindow ⟨s.reg 30#5,48⟩ s.mem)
    (agreement : BorrowAgreement scope.protected s actual)
    (permissions : ScopedPermissions scope s.mem)
    (placed : ScheduledCode env riscvInstructions base actual)
    (ram : ∀ p, scope.protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (state : StateAgrees machine actual) :
    let events := loopObservations compareCycle s 6
    ∃ final out, SailRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement scope.protected (loop compareCycle 6 s) out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  have path := compare_replay pc count image code (compare_grants count left right)
  exact retire_wrapper_replay path agreement permissions placed ram board state

#print axioms Probe.retire
#print axioms retire_compare
#print axioms probe_grants
#print axioms compare_grants

end Crypto.BlsG1InSubgroup.RISCV64
