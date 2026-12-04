import Proofs.AES128GHASH.RISCV64.LinkedReplay

namespace AES128GHASH.RV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule)
open Crypto.Keccak256 (byteLength fetchBytes)
open Crypto.ARM64.Imported (address_reconstruct read8_of_cell)

theorem fetch_agrees {base : Addr} {P : Addr → Prop} {s t : CPU}
    (same : BorrowAgreement P s t)
    (image : ∀ j < byteLength imageBytes, P (base + BitVec.ofNat 64 j)) :
    fetch base s = fetch base t := by
  unfold fetch
  rw [← same.pc]
  let off := (s.pc - base).toNat
  change (decodeAt off).bind _ = (decodeAt off).bind _
  cases picked : decodeAt off with
  | none => rfl
  | some op =>
    obtain ⟨site⟩ := declared_site picked
    let before := site.before
    let current := site.bytes
    let after := site.after
    have partition : imageBytes = before ++ current :: after := site.partition
    have located : off = byteLength before := by simpa only [Nat.zero_add] using site.address
    have sized : current.size = op.width := site.size
    have inside : off + op.width ≤ byteLength imageBytes := by
      rw [partition, located, ← sized]
      simp only [byteLength, List.flatMap_append, List.flatMap_cons, List.length_append, Array.length_toList]
      omega
    simp only [Option.bind_some, fetchBytes]
    apply congrArg decodeGhash
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j present
    have jFit := List.mem_range.mp present
    have pc : base + BitVec.ofNat 64 off = s.pc := address_reconstruct base s.pc
    have keep : P (s.pc + BitVec.ofNat 64 j) := by
      rw [← pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact image (off + j) (by omega)
    exact congrArg UInt8.ofBitVec (read8_of_cell _ (same.memory _ keep))

/-- Apply a memory overlay between linked instructions while recording the
    same operations and observations as the serial path. -/
inductive ScheduledReplay (base : Addr) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → List GhashOp → List (List Access) → CPU → Prop where
  | nil (tick : Nat) (start : CPU) : ScheduledReplay base env tick start [] [] start
  | step {tick : Nat} {start out : CPU} {op : GhashOp} {ops : List GhashOp} {events : List (List Access)}
      (fetched : fetch base (start.write (env.advance tick start)) = some op)
      (allowed : (op.accesses (start.write (env.advance tick start))).all
        (Access.permitted (env.advance tick start)) = true)
      (later : ScheduledReplay base env (tick + 1)
        (op.step (start.write (env.advance tick start))) ops events out) :
      ScheduledReplay base env tick start (op :: ops)
        (op.accesses (start.write (env.advance tick start)) :: events) out

theorem Replay.scheduled {base : Addr} {start out : CPU} {P : Addr → Prop}
    {ops : List GhashOp} {events : List (List Access)}
    (path : Replay base start ops events out) (env : MemorySchedule P)
    (image : ∀ j < byteLength imageBytes, P (base + BitVec.ofNat 64 j))
    (within : ∀ step ∈ events, ∀ a ∈ step, a.Within P)
    (tick : Nat) (other : CPU) (agree : BorrowAgreement P start other) :
    ∃ actual, ScheduledReplay base env tick other ops events actual ∧ BorrowAgreement P out actual := by
  induction path generalizing tick other with
  | nil => exact ⟨other, .nil tick other, agree⟩
  | @step start out op ops events fetched allowed later ih =>
    let current := other.write (env.advance tick other)
    have overlay : BorrowAgreement P other current := ⟨rfl, rfl, env.preserves tick other⟩
    have before := agree.trans overlay
    have traces := op.accesses_agree before
    have one (a : Access) (present : a ∈ op.accesses start) : a.Within P :=
      within _ (List.mem_cons_self ..) a present
    have actualFetch : fetch base current = some op := (fetch_agrees before image).symm.trans fetched
    have actualAllowed : (op.accesses current).all (Access.permitted current.mem) = true := by
      rw [← traces]
      apply List.all_eq_true.mpr
      intro a present
      rw [← a.permitted_agrees start.mem current.mem P before.memory (one a present)]
      exact List.all_eq_true.mp allowed a present
    have after := op.step_agrees before one
    obtain ⟨finish, rest, final⟩ := ih
      (fun step seen => within step (List.mem_cons_of_mem _ seen)) (tick + 1) (op.step current) after
    have first : ScheduledReplay base env tick other (op :: ops) (op.accesses current :: events) finish :=
      .step actualFetch actualAllowed rest
    exact ⟨finish, by rwa [traces], final⟩

theorem Replay.scheduled_borrowed {base : Addr} {start out : CPU} {scope : BorrowScope}
    {ops : List GhashOp} {events : List (List Access)}
    (path : Replay base start ops events out) (env : MemorySchedule scope.protected)
    (image : ∀ j < byteLength imageBytes, scope.protected (base + BitVec.ofNat 64 j))
    (borrows : ∀ step ∈ events, ∀ a ∈ step, CallAccess scope (Crypto.RISCV64.memoryEvent a))
    (tick : Nat) :
    ∃ actual, ScheduledReplay base env tick start ops events actual ∧
      BorrowAgreement scope.protected out actual :=
  path.scheduled env image
    (fun step seen a hit => Crypto.HMACSHA256.RISCV64.within_scope (borrows step seen a hit))
    tick start (.refl _ _)

#print axioms Replay.scheduled_borrowed
end AES128GHASH.RV64
