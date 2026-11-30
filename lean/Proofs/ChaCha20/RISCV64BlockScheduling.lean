import Proofs.ChaCha20.RISCV64BlockTrace
import Proofs.HMACSHA256.RISCV64Scheduling

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)

private theorem fetch_agrees {P : Addr → Prop} {s t : CPU} (base : Addr)
    (agree : BorrowAgreement P s t) (image : ∀ i < blockSize, P (atByte base i)) :
    fetch base s = fetch base t := by
  unfold fetch
  rw [← agree.pc]
  let off := (s.pc - base).toNat
  change (decodeAt off).bind _ = (decodeAt off).bind _
  cases atSite : decodeAt off with
  | none => rfl
  | some op =>
    have room := (block_decoded_site atSite).1.2
    simp only [Option.bind_some, Crypto.Keccak256.fetchBytes]
    apply congrArg decodeChunk
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j hj
    have inside := List.mem_range.mp hj
    have pc : atByte base off = s.pc := address_reconstruct base s.pc
    have held : P (atByte s.pc j) := by
      rw [← pc, atByte_add]
      exact image _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ held))

theorem Op.accesses_agree {P : Addr → Prop} {s t : CPU} (op : Op) (same : BorrowAgreement P s t) :
    op.accesses s = op.accesses t := by
  cases op with
  | core i => exact i.accesses_agree same
  | addImmediateWord => simp [Op.accesses, same.pc]

theorem Op.step_agrees {P : Addr → Prop} {s t : CPU} (op : Op) (same : BorrowAgreement P s t)
    (inside : ∀ a ∈ op.accesses s, a.Within P) :
    BorrowAgreement P (op.step s) (op.step t) := by
  cases op with
  | core i => exact i.step_agree same inside
  | addImmediateWord dst src imm width =>
    have source : s.reg src = t.reg src := by simp [CPU.reg, same.registers]
    exact ⟨by simp [Op.step, CPU.advance, CPU.put, same.pc],
      by simp [Op.step, CPU.advance, CPU.put, same.registers, source], same.memory⟩

theorem BlockReplay.event_count {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (replay : BlockReplay base s code events t) : events.length = code.length := by
  induction replay with
  | nil => rfl
  | step _ _ _ ih => exact congrArg (· + 1) ih

theorem BlockReplay.borrowed_accesses {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (replay : BlockReplay base s code events t) {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction replay with
  | nil => simp
  | @step s t op tail events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow grant a (List.all_eq_true.mp allowed a belongs)
    · exact ih (grant.preserved (op.perm s)) step later a belongs

inductive ScheduledBlockExecution (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List Op → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledBlockExecution base schedule tick s [] [] s
  | step {tick : Nat} {s out : CPU} {op : Op} {code : List Op} {events : List (List Access)}
      (fetched : fetch base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (later : ScheduledBlockExecution base schedule (tick + 1)
        (op.step (s.write (schedule.advance tick s))) code events out) :
      ScheduledBlockExecution base schedule tick s (op :: code)
        (op.accesses (s.write (schedule.advance tick s)) :: events) out

theorem BlockReplay.scheduled {base : Addr} {s t out : CPU} {code : List Op} {events : List (List Access)}
    (replay : BlockReplay base s code events out) {P : Addr → Prop} (schedule : MemorySchedule P) (tick : Nat)
    (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (image : ∀ i < blockSize, P (atByte base i)) :
    ∃ result, ScheduledBlockExecution base schedule tick t code events result ∧ BorrowAgreement P out result := by
  induction replay generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s out op code events fetched grants replay ih =>
    let advanced := t.write (schedule.advance tick t)
    have protectedBefore : BorrowAgreement P s advanced :=
      agreement.trans ⟨rfl, rfl, schedule.preserves tick t⟩
    have observed := op.accesses_agree protectedBefore
    have protectedAccess (a : Access) (read : a ∈ op.accesses s) : a.Within P :=
      within _ List.mem_cons_self a read
    have allowed : (op.accesses advanced).all (Access.permitted advanced.mem) = true := by
      rw [← observed]
      apply List.all_eq_true.mpr
      intro a hit
      rw [← a.permitted_agrees s.mem advanced.mem P protectedBefore.memory (protectedAccess a hit)]
      exact List.all_eq_true.mp grants a hit
    have fetched' := (fetch_agrees base protectedBefore image).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees protectedBefore protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step fetched' allowed remaining, final⟩

theorem BlockReplay.scheduled_borrowed {base : Addr} {s out : CPU} {code : List Op} {events : List (List Access)}
    (replay : BlockReplay base s code events out) {scope : BorrowScope}
    (grant : ScopedPermissions scope s.mem) (image : ∀ i < blockSize, scope.protected (atByte base i))
    (schedule : MemorySchedule scope.protected) :
    ∃ result, ScheduledBlockExecution base schedule 0 s code events result ∧ BorrowAgreement scope.protected out result := by
  apply replay.scheduled schedule 0 (BorrowAgreement.refl _ _)
  · intro e observed a visited
    exact within_scope (replay.borrowed_accesses grant e observed a visited)
  · exact image

end Crypto.ChaCha20.RISCV64
