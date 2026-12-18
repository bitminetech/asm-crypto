import Proofs.BlsG2Decode.RISCVFinalize
import Proofs.BlsG2Decode.Decision

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.BlsG2Uncompress.RISCV64 (callerBytes)
open Crypto.BlsG2InSubgroup.RISCV64 (stepsBound)
open Crypto.BlsG2Double (readPoint decode)
open Crypto.BlsG2InSubgroup (bit test)

def instructionBound := BlsG2Uncompress.RISCV64.instructionBound + stepsBound + 259

variable {base : Addr} {c d : Call base} {a : Environment c} {b : Environment d}

def Completed (a : Environment c) (b : Environment d) : Prop :=
  ∃ e m n s t, e.length ≤ instructionBound ∧ Trace c a e m s ∧ Trace d b e n t ∧
    Result base c.cpu s ∧ Result base d.cpu t

theorem close_rejected (same : SamePublic c.cpu d.cpu)
    (x : Trace c a e m s) (y : Trace d b e n t) (budget : e.length + 16 ≤ instructionBound)
    (pcS : s.pc = base + 112#64) (pcT : t.pc = base + 112#64)
    (hs : Pending base c.cpu s) (ht : Pending base d.cpu t)
    (bad : reference (callerBytes c.cpu) = none) : Completed a b := by
  obtain ⟨f, i, j, u, v, size, left, right, doneS, doneT⟩ :=
    retire_reject_pair (envS := a.schedule) (envT := b.schedule) (tick := e.length)
      c.res d.res same pcS pcT hs ht bad (by rw [← same.bytes]; exact bad)
      x.read y.read x.board y.board x.state y.state
  exact ⟨_, i, j, u, v, by rw [List.length_append]; omega, x.extend left, y.extend right, doneS, doneT⟩

theorem close_accepted {p : BlsG2Neg.Point} (same : SamePublic c.cpu d.cpu)
    (x : Trace c a e m s) (y : Trace d b e n t) (budget : e.length + 235 ≤ instructionBound)
    (pcS : s.pc = base + 54#64) (pcT : t.pc = base + 54#64)
    (hs : Pending base c.cpu s) (ht : Pending base d.cpu t)
    (good : reference (callerBytes c.cpu) = some p)
    (ps : readPoint s.mem (pointSlot c.cpu).base = p)
    (pt : readPoint t.mem (pointSlot d.cpu).base = p) : Completed a b := by
  obtain ⟨f, i, j, u, v, size, left, right, doneS, doneT⟩ :=
    retire_accept_pair (envS := a.schedule) (envT := b.schedule) (tick := e.length)
      c.res d.res same pcS pcT hs ht good (by rw [← same.bytes]; exact good)
      ps pt x.read y.read
      (fun p hit => (x.run.grants p (.inr (.inr hit))).1.trans (c.res.memory.writeOutput p hit))
      (fun p hit => (y.run.grants p (.inr (.inr hit))).1.trans (d.res.memory.writeOutput p hit))
      x.board y.board x.state y.state
  exact ⟨_, i, j, u, v, by rw [List.length_append]; omega, x.extend left, y.extend right, doneS, doneT⟩

theorem close_predicate {p : BlsG2Neg.Point} (same : SamePublic c.cpu d.cpu)
    (x : Trace c a e m s) (y : Trace d b e n t) (budget : e.length + 237 ≤ instructionBound)
    (hs : GroupResult base c.cpu s p) (ht : GroupResult base d.cpu t p)
    (parsed : BlsG2Uncompress.reference (callerBytes c.cpu) = some p) : Completed a b := by
  obtain ⟨i, u, left, pcS, holdS, memS⟩ := retire_flag_dispatch (env := a.schedule) (tick := e.length)
    hs.pc hs.pending c.res x.read x.board x.state
  obtain ⟨j, v, right, pcT, holdT, memT⟩ := retire_flag_dispatch (env := b.schedule) (tick := e.length)
    ht.pc ht.pending d.res y.read y.board y.state
  rw [← subgroup_routes_public (hs.pc.trans ht.pc.symm)
    (by rw [hs.pending.stack, ht.pending.stack, same.stack])] at right
  rw [hs.flag] at pcS
  rw [ht.flag] at pcT
  by_cases zero : bit (test (decode p)) = 0#64
  · rw [if_pos zero] at pcS pcT
    refine close_rejected same (x.extend left) (y.extend right) ?_ pcS pcT holdS holdT
      (reject_flag parsed rfl zero).1
    rw [List.length_append, observations_length]; change e.length + 2 + 16 ≤ _; omega
  · rw [if_neg zero] at pcS pcT
    refine close_accepted same (x.extend left) (y.extend right) ?_ pcS pcT holdS holdT
      (accept_flag parsed rfl zero).1 (memS.trans hs.point) (memT.trans ht.point)
    rw [List.length_append, observations_length]; change e.length + 2 + 235 ≤ _; omega

theorem retire_pair (c d : Call base) (a : Environment c) (b : Environment d)
    (same : SamePublic c.cpu d.cpu) : Completed a b := by
  obtain ⟨e, m, n, s, t, bound, x, y, hs, ht⟩ := through_guard c d a b same
  cases parsed : BlsG2Uncompress.reference (callerBytes c.cpu) with
  | none =>
    refine close_rejected same x y ?_ (by simpa [parsed] using hs.pc)
      (by simpa [← same.bytes, parsed] using ht.pc) hs.pending ht.pending (reject_parser parsed).1
    unfold instructionBound; omega
  | some p =>
    obtain ⟨i, u, left, holdS, readyS⟩ := enter_predicate x hs parsed
    obtain ⟨j, v, right, holdT, readyT⟩ := enter_predicate y ht (same.bytes ▸ parsed :
      BlsG2Uncompress.reference (callerBytes d.cpu) = some p)
    rw [← subgroup_launch_public (hs.pc.trans (by rw [ht.pc, same.bytes]))
      (by rw [hs.pending.stack, ht.pending.stack, same.stack])] at right
    obtain ⟨f, k, l, r, w, size, first, second, doneS, doneT⟩ :=
      run_predicate left right holdS holdT readyS readyT same
    refine close_predicate same first second ?_ doneS doneT parsed
    rw [List.length_append, List.length_append, observations_length]
    change e.length + 3 + f.length + 237 ≤ _
    unfold instructionBound; omega

#print axioms close_rejected
#print axioms close_accepted
#print axioms close_predicate
#print axioms retire_pair

end Crypto.BlsG2Decode.RISCV64
