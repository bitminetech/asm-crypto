import Proofs.Poly1305.RISCV64CallSites
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions permitted_access_borrow)

inductive LinkedReplay (routines : List CallRoutine) (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : LinkedReplay routines base s [] s
  | step {s t : CPU} {r : CallRoutine} {op : Op} {events : List (List Access)}
      (member : r ∈ routines)
      (fetched : fetch (routineInstructions r) (routineAddress base r) s = some op)
      (grants : (op.accesses s).all (Access.permitted s.mem) = true)
      (tail : LinkedReplay routines base (op.step s) events t) :
      LinkedReplay routines base s (op.accesses s :: events) t

theorem Replay.linked {routines : List CallRoutine} {base : Addr} {r : CallRoutine} {s t : CPU} {ops : List Op} {events : List (List Access)}
    (run : Replay (routineInstructions r) (routineAddress base r) s ops events t) (member : r ∈ routines) :
    LinkedReplay routines base s events t := by
  induction run with
  | nil => exact .nil _
  | step fetched grants _ ih => exact .step member fetched grants ih

theorem LinkedReplay.append {routines : List CallRoutine} {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (front : LinkedReplay routines base s a t) (back : LinkedReplay routines base t b u) :
    LinkedReplay routines base s (a ++ b) u := by
  induction front with
  | nil => exact back
  | step member fetched grants _ ih => exact .step member fetched grants (ih back)

theorem call_replay {routines : List CallRoutine} {base : Addr} (r : CallLabel) (s : CPU) (member : r.caller ∈ routines)
    (site : s.pc = callPC base r) (code : loaded (routineInstructions r.caller) (routineAddress base r.caller) s)
    (grants : ((callInstruction r).accesses s).all (Access.permitted s.mem) = true) :
    LinkedReplay routines base s [(callInstruction r).accesses s]
      {s.put 1#5 (resume base r) with pc := routineAddress base r.callee} := by
  obtain ⟨fetched, effect⟩ := checked_call r s site code
  rw [← effect]
  exact .step member fetched grants (.nil _)

theorem LinkedReplay.read_grant {routines : List CallRoutine} {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay routines base s events t) (p : Addr) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction run with
  | nil => exact read
  | @step s t r op xs _ _ _ _ ih => exact ih ((op.memory_grants s p n).2 read)

theorem LinkedReplay.write_grant {routines : List CallRoutine} {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay routines base s events t) (p : Addr) (n : Nat) :
    t.mem.canWrite p n = s.mem.canWrite p n := by
  induction run with
  | nil => rfl
  | @step s t r op xs _ _ _ _ ih => exact ih.trans (op.memory_grants s p n).1

theorem LinkedReplay.keeps_code {routines : List CallRoutine} {base : Addr}
    {s t : CPU} {events : List (List Access)} (run : LinkedReplay routines base s events t)
    {bytes : List (Array UInt8)} {address : Addr} (entry : CodeGrants bytes address s)
    (source : loaded bytes address s) : CodeGrants bytes address t ∧ loaded bytes address t := by
  induction run with
  | nil => exact ⟨entry, source⟩
  | @step s t r op events _ _ allowed _ ih =>
    exact ih (entry.keep op) (loaded_after_instruction source entry allowed)

theorem LinkedReplay.borrowed_accesses {routines : List CallRoutine} {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : LinkedReplay routines base s events t) {scope : BorrowScope} (authority : ScopedPermissions scope s.mem) :
    ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (memoryEvent a) := by
  induction run with
  | nil => simp
  | @step s t r op events _ _ allowed _ ih =>
    intro step observed a belongs
    rcases List.mem_cons.mp observed with rfl | later
    · exact permitted_access_borrow authority a (List.all_eq_true.mp allowed a belongs)
    · exact ih (authority.preserved (op.permissions s)) step later a belongs

inductive LinkedSchedule (routines : List CallRoutine) (base : Addr) {P : Addr → Prop} (schedule : MemorySchedule P) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : LinkedSchedule routines base schedule tick s [] s
  | step {tick : Nat} {s t : CPU} {r : CallRoutine} {op : Op} {events : List (List Access)}
      (member : r ∈ routines)
      (fetched : fetch (routineInstructions r) (routineAddress base r) (s.write (schedule.advance tick s)) = some op)
      (grants : (op.accesses (s.write (schedule.advance tick s))).all (Access.permitted (schedule.advance tick s)) = true)
      (tail : LinkedSchedule routines base schedule (tick + 1) (op.step (s.write (schedule.advance tick s))) events t) :
    LinkedSchedule routines base schedule tick s (op.accesses (s.write (schedule.advance tick s)) :: events) t

theorem LinkedReplay.scheduled {routines : List CallRoutine} {base : Addr} {s t u : CPU} {events : List (List Access)}
    (run : LinkedReplay routines base s events u) {P : Addr → Prop} (schedule : MemorySchedule P)
    (tick : Nat) (agreement : BorrowAgreement P s t) (within : ∀ e ∈ events, ∀ a ∈ e, a.Within P)
    (code : ∀ r ∈ routines, ∀ i, i < byteLength (routineInstructions r) → P (routineAddress base r + BitVec.ofNat 64 i)) :
    ∃ result, LinkedSchedule routines base schedule tick t events result ∧ BorrowAgreement P u result := by
  induction run generalizing t tick with
  | nil => exact ⟨t, .nil tick t, agreement⟩
  | @step s u r op events member fetched grants _ ih =>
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
    have fetched' := (fetch_agrees (routineInstructions r) (routineAddress base r) protectedBefore (code r member)).symm.trans fetched
    obtain ⟨result, remaining, final⟩ := ih (tick + 1) (op.step_agrees protectedBefore protectedAccess)
      (fun e hit => within e (List.mem_cons_of_mem _ hit))
    rw [observed]
    exact ⟨result, .step member fetched' allowed remaining, final⟩

end Crypto.Poly1305.RISCV64
