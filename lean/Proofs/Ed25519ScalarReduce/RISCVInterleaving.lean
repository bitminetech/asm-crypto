import Proofs.Ed25519ScalarReduce.RISCVLinked

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 11000
set_option maxHeartbeats 3900000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Scheduled SailRun)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (canExec_cells_eq read8_of_cell)
open Crypto.RISCV64.SailPort

structure HoldsText (base : Addr) (scope : BorrowScope) : Prop where
  held : ∀ text : Text, ∀ i < (text.region base).bytes, scope.protected (text.address base + BitVec.ofNat 64 i)

theorem Invocation.holds_text {base : Addr} (call : Invocation base) : HoldsText base (scopeAt base call.cpu) :=
  ⟨call.code_held⟩

inductive ScheduledPath (base : Addr) {scope : BorrowScope} (env : MemorySchedule scope.protected) :
    Nat → CPU → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (s : CPU) : ScheduledPath base env tick s [] s
  | segment {tick : Nat} {s mid out : CPU} {head rest : List (List Access)} (text : Text)
      (place : Placed base s)
      (front : Scheduled text.bytes (text.address base) env tick s head mid)
      (tail : ScheduledPath base env (tick + head.length) mid rest out) :
    ScheduledPath base env tick s (head ++ rest) out

private theorem replay_scope {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events : List (List Access)}
    (run : Replay bytes base s events t) {scope : BorrowScope} (rights : ScopedPermissions scope s.mem) :
    ScopedPermissions scope t.mem := by
  induction run with
  | nil => exact rights
  | @step s _ op _ _ _ _ ih => exact ih (rights.preserved (op.permissions s))

theorem Path.borrowed_accesses {base : Addr} {s out : CPU} {events : List (List Access)}
    (path : Path base s events out) {scope : BorrowScope} (permissions : ScopedPermissions scope s.mem) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a) := by
  induction path with
  | nil => simp
  | segment _ head _ ih =>
    intro e hit
    rcases List.mem_append.mp hit with before | after
    · exact head.borrowed_accesses permissions e before
    · exact ih (replay_scope head permissions) e after

private theorem Placed.agreement {base : Addr} {s t : CPU} (placed : Placed base s)
    {scope : BorrowScope} (holds : HoldsText base scope) (agree : BorrowAgreement scope.protected s t) :
    Placed base t := by
  refine ⟨?_, ?_, placed.align⟩
  · intro text i hit
    have owned := holds.held text i (by change i < byteLength text.bytes + 2; omega)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (agree.memory _ owned).symm)).trans (placed.image text i hit)
  · intro text
    have cells (i : Nat) (hit : i < (text.region base).bytes) := agree.memory _ (holds.held text i hit)
    exact (canExec_cells_eq _ _ _ _ cells).symm.trans (placed.exec text)

theorem Path.scheduled {base : Addr} {s serial actual : CPU} {events : List (List Access)} (path : Path base s events serial)
    {scope : BorrowScope} (env : MemorySchedule scope.protected) (tick : Nat) (placed : Placed base s)
    (held : HoldsText base scope) (agree : BorrowAgreement scope.protected s actual)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a)) :
    ∃ out, ScheduledPath base env tick actual events out ∧ BorrowAgreement scope.protected serial out := by
  induction path generalizing actual tick with
  | nil => exact ⟨actual, .nil tick actual, agree⟩
  | @segment s mid out head tail text front _ ih =>
    obtain ⟨middle, ran, agreeMid⟩ := front.scheduled env tick agree
      (fun e hit a member => within_scope (rights e (List.mem_append_left _ hit) a member))
      (fun i hit => held.held text i (by change i < byteLength text.bytes + 2; omega))
    obtain ⟨final, rest, agreeFinal⟩ := ih (tick + head.length)
      ((Path.segment text front (.nil mid)).keeps_placed placed) agreeMid
      (fun e hit => rights e (List.mem_append_right _ hit))
    exact ⟨final, .segment text (placed.agreement held agree) ran rest, agreeFinal⟩

private theorem append_sail {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {m n k : Machine} {s t u : CPU} {x y : List (List Access)}
    (one : SailRun env tick m s x n t) (two : SailRun env (tick + x.length) n t y k u) :
    SailRun env tick m s (x ++ y) k u := by
  induction one with
  | nil => exact two
  | @cons tick m next final s out op ast events decoded projection executed _ ih =>
    have rest : SailRun env (tick + 1 + events.length) final out y k u := by
      simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm events.length 1] using two
    exact .cons decoded projection executed (ih rest)

structure SailPlacement (base : Addr) (scope : BorrowScope) : Prop where
  held : HoldsText base scope
  text : ∀ text : Text, RAMWindow (text.address base) (text.region base).bytes
  data : ∀ p, scope.protected p → RAMWindow p 1

theorem ScheduledPath.to_sail {base : Addr} {s out : CPU} {scope : BorrowScope} {env : MemorySchedule scope.protected}
    {tick : Nat} {events : List (List Access)} (path : ScheduledPath base env tick s events out)
    (placement : SailPlacement base scope)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess scope (memoryEvent a))
    {m : Machine} (board : ScalarBoard m) (view : StateAgrees m s) :
    ∃ final, SailRun env tick m s events final out ∧ StateAgrees final out ∧ SystemRegistersAgree m final := by
  induction path generalizing m with
  | nil => exact ⟨m, .nil _ _ _, view, fun _ _ => rfl⟩
  | @segment tick s mid out head rest text places front _ ih =>
    have scheduledText : ScheduledCode env text.bytes (text.address base) s := by
      refine ⟨places.image text, ⟨placement.text text, places.exec text, text.verified.packed⟩, ?_, ?_⟩
      · intro i hit
        exact placement.held.held text i (by change i < byteLength text.bytes + 2; omega)
      · intro pos cpu allowed
        have cells (i : Nat) (inside : i < byteLength text.bytes + 2) :=
          env.preserves pos cpu _ (placement.held.held text i inside)
        exact (canExec_cells_eq _ _ _ _ cells).symm.trans allowed
    obtain ⟨midMachine, first, agreesMid, systemMid⟩ := front.to_sail text.verified scheduledText placement.data
      (fun e hit => rights e (List.mem_append_left _ hit)) board view
    obtain ⟨final, tail, agree, system⟩ := ih (fun e hit => rights e (List.mem_append_right _ hit))
      (board.of_system systemMid) agreesMid
    exact ⟨final, append_sail first tail, agree, systemMid.trans system⟩

end Crypto.Ed25519.ScalarReduce.RISCV64
