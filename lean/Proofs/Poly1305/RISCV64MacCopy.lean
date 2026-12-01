import Proofs.Poly1305.RISCV64MacAbsorb

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.ARM64.Imported (address_delta read8_of_cell read8_write8 cells_write8_outside)
open Crypto.Keccak256 (byteLength)

def macTailCopies : Nat → List Op
  | 0 => []
  | n + 1 => macTailCopies n ++ macTailCopy

structure MacCopyPrefix (before out : CPU) (n : Nat) : Prop where
  index : out.reg 7#5 = BitVec.ofNat 64 n
  pc : out.pc = if n < macTailCount before then before.pc else before.pc + 22#64
  stack : out.reg 2#5 = before.reg 2#5
  source : macTailSource out = macTailSource before
  count : out.reg 21#5 = before.reg 21#5
  tag : out.reg 19#5 = before.reg 19#5
  bytes : ∀ i < n, out.mem.read8 (macTailTarget before + BitVec.ofNat 64 i) =
    before.mem.read8 (macTailSource before + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - macTailTarget before).toNat → out.mem.cells p = before.mem.cells p

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5800000 in
theorem mac_copy_prefix (s : CPU) (n : Nat) (index : s.reg 7#5 = 0#64)
    (nonzero : 0 < macTailCount s) (short : macTailCount s < 16) (fits : n ≤ macTailCount s)
    (apart : ∀ i < macTailCount s, 16 ≤ (macTailSource s + BitVec.ofNat 64 i - macTailTarget s).toNat) :
    MacCopyPrefix s (execute (macTailCopies n) s) n := by
  induction n with
  | zero =>
    refine ⟨index, by simp [macTailCopies, execute, nonzero], rfl, rfl, rfl, rfl,
      fun i hi => (Nat.not_lt_zero i hi).elim, fun _ _ => rfl⟩
  | succ n ih =>
    let mid := execute (macTailCopies n) s
    have before : MacCopyPrefix s mid n := ih (by omega)
    have count : macTailCount mid = macTailCount s := congrArg BitVec.toNat before.count
    have target : macTailTarget mid = macTailTarget s := by rw [macTailTarget, macTailTarget, before.stack]
    let out := execute macTailCopy mid
    obtain ⟨memory, pc, advanced, stack, source, tag, tailCount⟩ := mac_tail_copy_effect mid
    have counter : out.reg 7#5 = BitVec.ofNat 64 (n + 1) := by rw [advanced, before.index, BitVec.ofNat_add]
    have nextNat : (mid.reg 7#5 + 1#64).toNat = n + 1 := by
      rw [← advanced, counter, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have finish : out.pc = if n + 1 < macTailCount s then s.pc else s.pc + 22#64 := by
      rw [pc, nextNat, count, before.pc, if_pos (by omega : n < macTailCount s)]
    have written : out.mem = mid.mem.write8 (macTailTarget s + BitVec.ofNat 64 n)
        (mid.mem.read8 (macTailSource s + BitVec.ofNat 64 n)) := by
      rw [memory, target, before.source, before.index]
    simp only [macTailCopies, execute_append]
    refine ⟨counter, finish, stack.trans before.stack, source.trans before.source, tailCount.trans before.count,
      tag.trans before.tag, ?_, ?_⟩
    · intro i inside
      by_cases last : i = n
      · subst i
        rw [written, read8_write8, if_pos rfl]
        exact read8_of_cell _ (before.frame _ (by have h := apart n (by omega); omega))
      · rw [written, read8_write8, if_neg ?_]
        · exact before.bytes i (by omega)
        · intro same
          have eq := congrArg (fun p => (p - macTailTarget s).toNat) same
          simp only [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at eq
          exact last eq
    · intro p outside
      rw [written, cells_write8_outside]
      · exact before.frame p (by omega)
      · intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
        omega

theorem mac_copy_data (s : CPU) :
    dataEvents macTailCopy s = [.read (macTailSource s + s.reg 7#5) .byte, .write (macTailTarget s + s.reg 7#5) .byte] := by
  simp (config := {decide := true}) [dataEvents, macTailCopy, macTailSource, macTailTarget, scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, BitVec.add_assoc]
  rw [BitVec.add_comm (s.reg 7#5) 64#64]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
theorem mac_copy_replay {base : Word} (s : CPU) (n : Nat) (pc : s.pc = routineAddress base .authenticate + 0x56#64)
    (code : loaded macInstructions (routineAddress base .authenticate) s)
    (grants : CodeGrants macInstructions (routineAddress base .authenticate) s)
    (index : s.reg 7#5 = 0#64) (nonzero : 0 < macTailCount s) (short : macTailCount s < 16) (fits : n ≤ macTailCount s)
    (apart : ∀ i < macTailCount s, 16 ≤ (macTailSource s + BitVec.ofNat 64 i - macTailTarget s).toNat)
    (sourceRead : ∀ i < macTailCount s, s.mem.canRead (macTailSource s + BitVec.ofNat 64 i) 1 = true)
    (targetWrite : ∀ i < macTailCount s, s.mem.canWrite (macTailTarget s + BitVec.ofNat 64 i) 1 = true) :
    ∃ events, Replay macInstructions (routineAddress base .authenticate) s (macTailCopies n) events (execute (macTailCopies n) s) := by
  induction n with
  | zero => exact ⟨[], .nil _⟩
  | succ n ih =>
    obtain ⟨first, front⟩ := ih (by omega)
    let current := execute (macTailCopies n) s
    have copied := mac_copy_prefix s n index nonzero short (by omega) apart
    have mid : current.pc = routineAddress base .authenticate + 0x56#64 := by
      rw [copied.pc, if_pos (by omega : n < macTailCount s), pc]
    have data : DataGrants macTailCopy current := by
      apply data_grants_of_events
      rw [mac_copy_data, copied.source, copied.index,
        show macTailTarget current = macTailTarget s by rw [macTailTarget, macTailTarget, copied.stack]]
      intro a member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
        exact (execute_grants (macTailCopies n) s _ _).2 (sourceRead n (by omega))
      · simp only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true, Bool.true_and]
        rw [(execute_grants (macTailCopies n) s _ _).1]
        exact targetWrite n (by omega)
    obtain ⟨loaded, allowed⟩ := front.keeps_code code grants
    obtain ⟨last, back⟩ := fragment_replay mac_fragments_checked.2.2.2.2.1 mid loaded allowed data
    exact ⟨first ++ last, by simpa only [macTailCopies, execute_append] using front.append back⟩

end Crypto.Poly1305.RISCV64
