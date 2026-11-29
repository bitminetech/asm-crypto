import Proofs.Keccak256.RISCV64Policy
import Proofs.Keccak256.RISCV64DataGrants
import Proofs.HMACSHA256.RISCV64Scheduling

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)

private theorem fetch_agrees {P : Addr → Prop} {s t : CPU} (base : Addr)
    (agree : BorrowAgreement P s t) (image : ∀ i < codeBytes, P (base + BitVec.ofNat 64 i)) :
    fetch base s = fetch base t := by
  unfold fetch
  rw [← agree.pc]
  let off := (s.pc - base).toNat
  change (decodeAt off).bind _ = (decodeAt off).bind _
  cases known : decodeAt off with
  | none => rfl
  | some op =>
    obtain ⟨_, extent⟩ := decoded_extent known
    simp only [Option.bind_some, fetchBytes]
    apply congrArg decodeChunk
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j hit
    have within := List.mem_range.mp hit
    have pc : base + BitVec.ofNat 64 off = s.pc := address_reconstruct base s.pc
    have owned : P (s.pc + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact image (off + j) (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ owned))

private theorem core_observations (i : Crypto.HMACSHA256.RISCV64.Op) (s : CPU) :
    (Op.core i).observations s = i.accesses s := by
  cases i <;> rfl

theorem Op.observations_agree (op : Op) {P : Addr → Prop} {s t : CPU} (agree : BorrowAgreement P s t) :
    op.observations s = op.observations t := by
  cases op with
  | core i =>
    rw [core_observations, core_observations]
    exact Crypto.HMACSHA256.RISCV64.Op.accesses_agree i agree
  | xorImmediate => simp [Op.observations, agree.pc]

theorem Op.step_agrees (op : Op) {P : Addr → Prop} {s t : CPU} (agree : BorrowAgreement P s t)
    (within : ∀ access ∈ op.observations s, access.Within P) : BorrowAgreement P (op.step s) (op.step t) := by
  cases op with
  | core i =>
    rw [core_observations] at within
    exact Crypto.HMACSHA256.RISCV64.Op.step_agree i agree within
  | xorImmediate dst src imm =>
    have reg : s.reg src = t.reg src := by simp [Crypto.RISCV64.CPU.reg, agree.registers]
    exact ⟨by simp [Op.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, agree.pc],
      by simp [Op.step, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, reg, agree.registers], agree.memory⟩

theorem Execution.borrowed_accesses {base : Addr} {s out : CPU} {code : List Op} {events : List Access}
    (run : Execution base s code events out) {scope : BorrowScope} (scopePerm : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, CallAccess scope (memoryEvent e) := by
  induction run with
  | nil => simp
  | @step cpu _ op _ _ _ grants _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with now | later
    · exact permitted_access_borrow scopePerm e (List.all_eq_true.mp grants e now)
    · exact ih (scopePerm.preserved (fun p => op.mem_perm cpu p)) e later

inductive ScheduledExecution (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List Op → List Access → CPU → Prop where
  | nil (tick : Nat) (cpu : CPU) : ScheduledExecution base schedule tick cpu [] [] cpu
  | step {tick : Nat} {cpu out : CPU} {op : Op} {code : List Op} {events : List Access}
      (fetched : fetch base (cpu.write (schedule.advance tick cpu)) = some op)
      (grants : (op.observations (cpu.write (schedule.advance tick cpu))).all
        (allowed (cpu.write (schedule.advance tick cpu))) = true)
      (later : ScheduledExecution base schedule (tick + 1)
        (op.step (cpu.write (schedule.advance tick cpu))) code events out) :
      ScheduledExecution base schedule tick cpu (op :: code)
        (op.observations (cpu.write (schedule.advance tick cpu)) ++ events) out

theorem Execution.scheduled {base : Addr} {s t out : CPU} {code : List Op} {events : List Access}
    (path : Execution base s code events out) {P : Addr → Prop} (schedule : MemorySchedule P) (tick : Nat)
    (agreement : BorrowAgreement P s t) (within : ∀ a ∈ events, a.Within P)
    (image : ∀ i < codeBytes, P (base + BitVec.ofNat 64 i)) :
    ∃ result, ScheduledExecution base schedule tick t code events result ∧ BorrowAgreement P out result := by
  induction path generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s out op code events fetched grants _ ih =>
    let advanced := t.write (schedule.advance tick t)
    have before : BorrowAgreement P s advanced :=
      agreement.trans ⟨rfl, rfl, schedule.preserves tick t⟩
    have fetch := (fetch_agrees base before image).symm.trans fetched
    have stepWithin (a : Access) (now : a ∈ op.observations s) : a.Within P :=
      within a (List.mem_append_left _ now)
    have observations := op.observations_agree before
    have allowed' : (op.observations advanced).all (allowed advanced) = true := by
      rw [← observations]
      apply List.all_eq_true.mpr
      intro a now
      change a.permitted advanced.mem = true
      rw [← a.permitted_agrees s.mem advanced.mem P before.memory (stepWithin a now)]
      exact List.all_eq_true.mp grants a now
    obtain ⟨result, later, final⟩ := ih (tick + 1) (op.step_agrees before stepWithin)
      (fun a h => within a (List.mem_append_right _ h))
    rw [observations]
    exact ⟨result, .step fetch allowed' later, final⟩

theorem Execution.scheduled_borrowed {base : Addr} {s out : CPU} {code : List Op} {events : List Access}
    (path : Execution base s code events out) {scope : BorrowScope} (scopePerm : ScopedPermissions scope s.mem)
    (codeExec : s.mem.canExec base codeBytes = true) (schedule : MemorySchedule scope.protected) :
    ∃ result, ScheduledExecution base schedule 0 s code events result ∧ BorrowAgreement scope.protected out result := by
  apply path.scheduled schedule 0 (BorrowAgreement.refl _ _)
  · intro a visited
    exact within_scope (path.borrowed_accesses scopePerm a visited)
  · intro i within
    exact scopePerm.exec _ ((allPerm_true_iff s.mem (·.x) base codeBytes).mp codeExec i within)

end Crypto.Keccak256.RISCV64
