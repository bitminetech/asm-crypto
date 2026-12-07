import Models.SHA512BlocksImage
import Proofs.SHA512Block.RISCV64GroupFrame

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (CPU Instruction Addr Branch)
open Crypto.Poly1305.RISCV64 (Op execute decodeChunk)
open Crypto.Reference.SHA512Block (State)

def groupBackEdge : List Op :=
  [scalar (.addi 26 26 (-1#64)) 2, scalar (.branch .ne 26 0 (-0x472#64)) 4]

set_option maxRecDepth 8192 in
theorem groupBackEdge_decodes :
    (((Crypto.SHA512Blocks.Image.RISCV64.drop 392).take 2).mapM decodeChunk) =
      some groupBackEdge := by decide +kernel

private theorem cursor_add (c : ReadCursor) (n m : Nat) :
    RoundCursor.atWords (RoundCursor.atWords c n) m = RoundCursor.atWords c (n + m) := by
  simp [RoundCursor.atWords, wordOffset, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]

private theorem groupReference_add (c : ReadCursor) (s : State) (n m : Nat) :
    groupReference (RoundCursor.atWords c n) (groupReference c s n) m = groupReference c s (n + m) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [groupReference, ih, cursor_add]
    rfl

private def counterWritten (s : CPU) (n : Nat) : CPU :=
  (s.advance 2).put 26 (BitVec.ofNat 64 n)

set_option maxRecDepth 4096 in
private theorem tail_exec (s : CPU) (n : Nat) (small : n < 10)
    (count : s.reg 26#5 = BitVec.ofNat 64 (n + 1)) :
    execute groupBackEdge s =
      if n = 0 then (counterWritten s n).advance 4
      else {counterWritten s n with pc := s.pc - 0x470#64} := by
  have val : s.reg 26 + (-1#64) = BitVec.ofNat 64 n := by
    rw [show s.reg 26 = _ from count, BitVec.ofNat_add, BitVec.add_assoc]
    simp
  have next : (scalar (.addi 26 26 (-1#64)) 2).step s = counterWritten s n := by
    change (s.advance 2).put 26 (s.reg 26 + (-1#64)) = _
    rw [val]
    rfl
  change (scalar (.branch .ne 26 0 (-0x472#64)) 4).step
    ((scalar (.addi 26 26 (-1#64)) 2).step s) = _
  rw [next]
  have nonzero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]
    rfl
  by_cases z : n = 0 <;>
    simp (config := {decide := true}) [scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Branch.taken, counterWritten, z,
      nonzero, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem changePC_view (s : CPU) (pc : Addr) :
    cursor {s with pc} = cursor s ∧ workingState {s with pc} = workingState s ∧
      ({s with pc} : CPU).reg 26#5 = s.reg 26#5 := ⟨rfl, rfl, rfl⟩

set_option maxRecDepth 4096 in
private theorem counter_view (s : CPU) (n : Nat) :
    cursor (counterWritten s n) = cursor s ∧ workingState (counterWritten s n) = workingState s ∧
      (counterWritten s n).reg 26#5 = BitVec.ofNat 64 n := by
  simp (config := {decide := true}) [counterWritten, cursor, workingState]

theorem groupBackEdge_effect (s : CPU) (n : Nat) (small : n < 10)
    (count : s.reg 26#5 = BitVec.ofNat 64 (n + 1)) :
    let out := execute groupBackEdge s
    cursor out = cursor s ∧
      workingState out = workingState s ∧
      out.reg 26#5 = BitVec.ofNat 64 n ∧
      out.pc = s.pc + (if n = 0 then 6#64 else -0x470#64) := by
  dsimp only
  rw [tail_exec s n small count]
  have facts := counter_view s n
  by_cases z : n = 0
  · simp only [z, if_true] at facts ⊢
    exact ⟨facts.1, facts.2.1, facts.2.2, by simp [counterWritten, BitVec.add_assoc]⟩
  · simp only [z, if_false]
    have view := changePC_view (counterWritten s n) (s.pc - 0x470#64)
    exact ⟨view.1.trans facts.1, view.2.1.trans facts.2.1, view.2.2.trans facts.2.2, by simp [BitVec.sub_eq_add_neg]⟩

def runGroups : Nat → CPU → CPU
  | 0, s => s
  | n + 1, s => runGroups n (execute groupBackEdge (execute (groupPrefix 8) s))

attribute [local irreducible] groupPrefix groupBackEdge
set_option maxRecDepth 4096 in
theorem runGroups_effect (n : Nat) (s : CPU) (small : n ≤ 10)
    (count : s.reg 26#5 = BitVec.ofNat 64 n) :
    let out := runGroups n s
    cursor out = RoundCursor.atWords (cursor s) (8 * n) ∧
      workingState out = groupReference (cursor s) (workingState s) (8 * n) ∧
      out.reg 26#5 = 0#64 ∧ out.pc = s.pc + (if n = 0 then 0#64 else 0x476#64) := by
  induction n generalizing s with
  | zero => exact ⟨by simp [runGroups, RoundCursor.atWords, wordOffset], rfl, count, by simp [runGroups]⟩
  | succ n ih =>
    let group := execute (groupPrefix 8) s
    let next := execute groupBackEdge group
    have eff := group_effect s
    have ctrl := group_control s
    have entered : group.reg 26#5 = BitVec.ofNat 64 (n + 1) := ctrl.2.1.trans count
    obtain ⟨cursorNext, stateNext, countNext, pcNext⟩ := groupBackEdge_effect group n (by omega) entered
    have tail := ih next (by omega) countNext
    change cursor (runGroups n next) = _ ∧ workingState (runGroups n next) = _ ∧
      (runGroups n next).reg 26#5 = _ ∧ (runGroups n next).pc = _
    have cursorGroup : cursor group = RoundCursor.atWords (cursor s) 8 := eff.1
    have stateGroup : workingState group = groupReference (cursor s) (workingState s) 8 := eff.2
    have pcGroup : group.pc = s.pc + 0x470#64 := ctrl.1
    have steps : 8 + 8 * n = 8 * (n + 1) := by omega
    refine ⟨?_, ?_, tail.2.2.1, ?_⟩
    · rw [tail.1, cursorNext, cursorGroup, cursor_add, steps]
    · rw [tail.2.1, cursorNext, stateNext, cursorGroup, stateGroup, groupReference_add, steps]
    · rw [tail.2.2.2, pcNext, pcGroup]
      by_cases z : n = 0 <;> simp [z, BitVec.add_assoc]

end Crypto.SHA512Block.RISCV64
