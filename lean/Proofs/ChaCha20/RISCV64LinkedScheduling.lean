import Proofs.ChaCha20.RISCV64XorSafety

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow within_scope)

set_option maxRecDepth 8192 in
private theorem fetched_agrees {P : Addr → Prop} {s t : CPU} (base : Addr)
    (agree : BorrowAgreement P s t) (main : ∀ i < blockSize, P (atByte base i))
    (wrapper : ∀ i < xorSize, P (atByte (atByte base xorOffset) i)) :
    fetchLinked base s = fetchLinked base t := by
  unfold fetchLinked
  rw [← agree.pc]
  let off := (s.pc - base).toNat
  change (linkedDecode off).bind _ = (linkedDecode off).bind _
  cases atSite : linkedDecode off with
  | none => rfl
  | some op =>
    have room := linked_extent atSite
    simp only [Option.bind_some, Crypto.Keccak256.fetchBytes]
    apply congrArg decodeChunk
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j hj
    have inside := List.mem_range.mp hj
    have pc : atByte base off = s.pc := address_reconstruct base s.pc
    have held : P (atByte s.pc j) := by
      rw [← pc, atByte_add]
      rcases room with block | wrapperSite
      · exact main _ (by omega)
      · obtain ⟨next, _, bound⟩ := wrapperSite
        have addr : atByte base (off + j) = atByte (atByte base xorOffset) (off - xorOffset + j) := by
          rw [atByte_add]
          rw [show xorOffset + (off - xorOffset + j) = off + j by omega]
        rw [addr]
        exact wrapper _ (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ held))

theorem LinkedExecution.event_count {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (path : LinkedExecution base s code events t) : events.length = code.length := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact congrArg (· + 1) ih

theorem LinkedExecution.borrowed_accesses {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (path : LinkedExecution base s code events t) {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | @step s t op tail events _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow grant a (List.all_eq_true.mp allowed a belongs)
    · exact ih (grant.preserved (op.perm s)) step later a belongs

inductive ScheduledLinkedExecution (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List Op → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledLinkedExecution base schedule tick s [] [] s
  | step {tick : Nat} {s out : CPU} {op : Op} {code : List Op} {events : List (List Access)}
      (fetched : fetchLinked base (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all
        (Access.permitted (schedule.advance tick s)) = true)
      (later : ScheduledLinkedExecution base schedule (tick + 1)
        (op.step (s.write (schedule.advance tick s))) code events out) :
      ScheduledLinkedExecution base schedule tick s (op :: code)
        (op.accesses (s.write (schedule.advance tick s)) :: events) out

theorem LinkedExecution.scheduled {base : Addr} {s t out : CPU} {code : List Op} {events : List (List Access)}
    (path : LinkedExecution base s code events out) {P : Addr → Prop} (schedule : MemorySchedule P) (tick : Nat)
    (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (block : ∀ i < blockSize, P (atByte base i)) (wrapper : ∀ i < xorSize, P (atByte (atByte base xorOffset) i)) :
    ∃ result, ScheduledLinkedExecution base schedule tick t code events result ∧ BorrowAgreement P out result := by
  induction path generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s out op code events fetched grants path ih =>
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
    have fetched' := (fetched_agrees base protectedBefore block wrapper).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees protectedBefore protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step fetched' allowed remaining, final⟩

theorem LinkedExecution.scheduled_borrowed {base : Addr} {s out : CPU} {code : List Op} {events : List (List Access)}
    (path : LinkedExecution base s code events out) {scope : BorrowScope}
    (grant : ScopedPermissions scope s.mem) (block : ∀ i < blockSize, scope.protected (atByte base i))
    (wrapper : ∀ i < xorSize, scope.protected (atByte (atByte base xorOffset) i))
    (schedule : MemorySchedule scope.protected) :
    ∃ result, ScheduledLinkedExecution base schedule 0 s code events result ∧ BorrowAgreement scope.protected out result := by
  apply path.scheduled schedule 0 (BorrowAgreement.refl _ _)
  · intro e observed a visited
    exact within_scope (path.borrowed_accesses grant e observed a visited)
  · exact block
  · exact wrapper

end Crypto.ChaCha20.RISCV64
