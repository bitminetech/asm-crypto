import Proofs.Ed25519PublicKey.RISCV64SHAScheduleAdmission
import Proofs.SHA512Block.RISCV64RoundLoopSail

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem round_data (s : CPU) (i : Nat) (fit : i < 8) :
    dataEvents (roundOps i) s = [.read (s.reg 24#5) .double, .read (s.reg 25#5) .double] := by
  have split : roundOps i = (roundOps i).take 2 ++ (roundOps i).drop 2 := (List.take_append_drop _ _).symm
  rw [split, dataEvents_append]
  have same : (roundOps i).take 2 = roundWords.take 2 := by
    interval_cases i <;> decide +kernel
  have head (u : CPU) : dataEvents ((roundOps i).take 2) u =
      [.read (u.reg 24#5 + 0#64) .double, .read (u.reg 25#5 + 0#64) .double] := by
    rw [same]
    let mid := execute (roundWords.take 1) u
    have stable : mid.reg 25#5 = u.reg 25#5 :=
      execute_keeps_register (roundWords.take 1) u 25#5 rfl
    change [Access.read (u.reg 24#5 + 0#64) .double, .read (mid.reg 25#5 + 0#64) .double] = _
    rw [stable]
  have tail (u : CPU) : dataEvents ((roundOps i).drop 2) u = [] := by
    interval_cases i <;> rfl
  rw [head, tail]
  simp only [BitVec.add_zero, List.append_nil]

private theorem dataGroup (s : CPU) (n : Nat) (fit : n ≤ 8) (a : Access)
    (present : a ∈ dataEvents (groupPrefix n) s) :
    ∃ j < n, a = .read (s.reg 24#5 + wordOffset j) .double ∨ a = .read (s.reg 25#5 + wordOffset j) .double := by
  induction n with
  | zero => cases present
  | succ n ih =>
    simp only [groupPrefix, dataEvents_append, List.mem_append] at present
    rcases present with front | last
    · obtain ⟨j, small, eq⟩ := ih (by omega) front
      exact ⟨j, by omega, eq⟩
    · rw [round_data _ _ (by omega)] at last
      simp only [List.mem_cons, List.not_mem_nil, or_false] at last
      have view := (groupPrefix_effect s n).1
      have table : (execute (groupPrefix n) s).reg 24#5 = s.reg 24#5 + wordOffset n :=
        congrArg ReadCursor.table view
      have message : (execute (groupPrefix n) s).reg 25#5 = s.reg 25#5 + wordOffset n :=
        congrArg ReadCursor.message view
      rw [table, message] at last
      exact ⟨n, by omega, last⟩

private theorem roundTail_data (s : CPU) : dataEvents groupBackEdge s = [] := rfl

attribute [local irreducible] groupPrefix groupBackEdge

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shaRounds_dataBounds (s : CPU) (n : Nat) (limit : n ≤ 10) (count : s.reg 26#5 = BitVec.ofNat 64 n)
    (a : Access) (present : a ∈ dataEvents (iterateGroups n) s) :
    ∃ j < 8 * n, a = .read (s.reg 24#5 + wordOffset j) .double ∨ a = .read (s.reg 25#5 + wordOffset j) .double := by
  induction n generalizing s with
  | zero => cases present
  | succ n ih =>
    simp only [iterateGroups, dataEvents_append, List.mem_append, roundTail_data, List.not_mem_nil, false_or] at present
    rcases present with front | rest
    · obtain ⟨j, fit, eq⟩ := dataGroup s 8 (by decide) a front
      exact ⟨j, by omega, eq⟩
    · let group := execute (groupPrefix 8) s
      let next := execute groupBackEdge group
      have body := (group_effect s).1
      have counter : group.reg 26#5 = BitVec.ofNat 64 (n + 1) := (group_control s).2.1.trans count
      have branch := groupBackEdge_effect group n (by omega) counter
      have progress : cursor next = RoundCursor.atWords (cursor s) 8 := branch.1.trans body
      obtain ⟨j, fit, eq⟩ := ih next (by omega) branch.2.2.1 rest
      have table := congrArg ReadCursor.table progress
      have message := congrArg ReadCursor.message progress
      change next.reg 24#5 = s.reg 24#5 + wordOffset 8 at table
      change next.reg 25#5 = s.reg 25#5 + wordOffset 8 at message
      rw [table, message] at eq
      refine ⟨8 + j, by omega, ?_⟩
      simpa only [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add] using eq

end Crypto.Ed25519.PublicKey.RISCV64
