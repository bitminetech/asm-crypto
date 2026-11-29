import Proofs.Keccak256.RISCV64Permutation
import Proofs.ARM64.ImportedTailCopy

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction)
open Crypto.ARM64.Imported (address_delta read8_write8 cells_write8_outside)

def copyGuard : Op := .core (.scalar ⟨.branch .geu 5#5 6#5 24#64, 4⟩)

def copyBody : List Op :=
  [.core (.scalar ⟨.add 30#5 7#5 5#5, 4⟩),
   .core (.scalar ⟨.load .byte 31#5 30#5 0#64, 4⟩),
   .core (.scalar ⟨.add 30#5 29#5 5#5, 4⟩),
   .core (.scalar ⟨.store .byte 31#5 30#5 0#64, 4⟩),
   .core (.scalar ⟨.addi 5#5 5#5 1#64, 2⟩),
   .core (.scalar ⟨.jump 0xffffffffffffffea#64, 2⟩)]

def copyCycle : List Op := copyGuard :: copyBody

def copyPrefix : Nat → List Op
  | 0 => []
  | n + 1 => copyPrefix n ++ copyCycle

theorem copyPrefix_saves (r : Crypto.RISCV64.Reg)
    (keeps : copyCycle.all (fun i => decide (i.destination ≠ some r)) = true)
    (n : Nat) (cpu : CPU) :
    (runRoundCode (copyPrefix n) cpu).reg r = cpu.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copyPrefix, runRoundCode_append, runRoundCode_register _ _ _]
    · exact ih
    · exact fun i member => of_decide_eq_true (List.all_eq_true.mp keeps i member)

theorem copyCycle_decoded :
    [0x4a, 0x4e, 0x52, 0x56, 0x5a, 0x5e, 0x60].map decodeAt =
      copyCycle.map some := by decide +kernel

private theorem copyBranch (cpu : CPU) (n rem : Nat) (small : n ≤ rem) (short : rem < 136)
    (index : cpu.reg 5#5 = BitVec.ofNat 64 n) (limit : cpu.reg 6#5 = BitVec.ofNat 64 rem) :
    Crypto.RISCV64.Branch.taken .geu (cpu.reg 5#5) (cpu.reg 6#5) = decide (rem ≤ n) := by
  unfold Crypto.RISCV64.Branch.taken
  rw [index, limit, BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : n < 2^64), Nat.mod_eq_of_lt (by omega : rem < 2^64)]
  by_cases more : n < rem <;> simp [more, show rem ≤ n ↔ ¬n < rem by omega]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem copy_cycle (base : Addr) (cpu : CPU) (n rem : Nat) (range : n < rem) (short : rem < 136)
    (pc : cpu.pc = base + 0x4a#64) (index : cpu.reg 5#5 = BitVec.ofNat 64 n)
    (limit : cpu.reg 6#5 = BitVec.ofNat 64 rem) :
    let out := runRoundCode copyCycle cpu
    out.pc = base + 0x4a#64 ∧ out.reg 5#5 = BitVec.ofNat 64 (n + 1) ∧
      out.mem = cpu.mem.write8 (cpu.reg 29#5 + BitVec.ofNat 64 n)
        (cpu.mem.read8 (cpu.reg 7#5 + BitVec.ofNat 64 n)) := by
  have taken := copyBranch cpu n rem (by omega) short index limit
  have go : copyGuard.step cpu = cpu.advance 4 := by
    simp [copyGuard, Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, taken, show ¬ rem ≤ n by omega]
  dsimp only
  simp only [copyCycle, runRoundCode, List.foldl_cons, go]
  simp (config := { decide := true }) [copyBody, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, BitVec.add_assoc, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    index, pc, BitVec.ofNat_add]
  simp (config := { decide := true }) [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.put,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.write]

private theorem copy_never_writes (cpu : CPU) (r : Crypto.RISCV64.Reg)
    (kept : r = 6#5 ∨ r = 7#5 ∨ r = 29#5) :
    (runRoundCode copyCycle cpu).reg r = cpu.reg r := by
  apply runRoundCode_register
  have check : copyCycle.all (fun op => decide (op.destination ≠ some r)) = true := by
    rcases kept with rfl | rfl | rfl <;> decide +kernel
  exact fun instr present => of_decide_eq_true (List.all_eq_true.mp check instr present)

private theorem same_offset {base : Addr} {a b : Nat} (aBound : a < 136) (bBound : b < 136) :
    base + BitVec.ofNat 64 a = base + BitVec.ofNat 64 b ↔ a = b := by
  rw [BitVec.add_right_inj, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2^64), Nat.mod_eq_of_lt (by omega : b < 2^64)]

theorem copy_fragments : checkFragment 0x4a [copyGuard] = true ∧
    checkFragment 0x4e copyBody = true := by decide +kernel

structure CopyState (base : Addr) (cpu out : CPU) (n rem : Nat) : Prop where
  pc : out.pc = base + 0x4a#64
  index : out.reg 5#5 = BitVec.ofNat 64 n
  limit : out.reg 6#5 = BitVec.ofNat 64 rem
  source : out.reg 7#5 = cpu.reg 7#5
  buffer : out.reg 29#5 = cpu.reg 29#5
  bytes : ∀ i < n, out.mem.read8 (cpu.reg 29#5 + BitVec.ofNat 64 i) =
    cpu.mem.read8 (cpu.reg 7#5 + BitVec.ofNat 64 i)
  frame : ∀ p, n ≤ (p - cpu.reg 29#5).toNat → out.mem.cells p = cpu.mem.cells p
  path : AddressPath base cpu (copyPrefix n)

theorem copy_prefix (base : Addr) (cpu : CPU) (rem : Nat) (short : rem < 136)
    (pc : cpu.pc = base + 0x4a#64) (index : cpu.reg 5#5 = 0#64)
    (limit : cpu.reg 6#5 = BitVec.ofNat 64 rem)
    (separated : ∀ i < rem, 136 ≤ (cpu.reg 7#5 + BitVec.ofNat 64 i - cpu.reg 29#5).toNat)
    (n : Nat) (bound : n ≤ rem) :
    CopyState base cpu (runRoundCode (copyPrefix n) cpu) n rem := by
  induction n with
  | zero => exact ⟨pc, index, limit, rfl, rfl, fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl, .nil cpu⟩
  | succ n ih =>
    let mid := runRoundCode (copyPrefix n) cpu
    have prior : CopyState base cpu mid n rem := ih (by omega)
    let out := runRoundCode copyCycle mid
    obtain ⟨following, count, stored⟩ :=
      copy_cycle base mid n rem (by omega) short prior.pc prior.index prior.limit
    have write : out.mem = mid.mem.write8 (cpu.reg 29#5 + BitVec.ofNat 64 n)
        (cpu.mem.read8 (cpu.reg 7#5 + BitVec.ofNat 64 n)) := by
      have read : mid.mem.read8 (cpu.reg 7#5 + BitVec.ofNat 64 n) =
          cpu.mem.read8 (cpu.reg 7#5 + BitVec.ofNat 64 n) := by
        unfold Arm64.Memory.read8
        rw [prior.frame _ (Nat.le_trans (by omega : n ≤ 136) (separated n (by omega)))]
      simpa only [prior.buffer, prior.source, read] using stored
    have proceed : (copyGuard.step mid).pc = base + 0x4e#64 := by
      have taken := copyBranch mid n rem (by omega) short prior.index prior.limit
      simp only [show ¬rem ≤ n by omega, decide_false] at taken
      simp [copyGuard, Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, taken, prior.pc, BitVec.add_assoc]
    have path : AddressPath base cpu (copyPrefix (n + 1)) :=
      prior.path.append ((fragment_path copy_fragments.1 prior.pc).append
        (fragment_path copy_fragments.2 proceed))
    rw [copyPrefix, runRoundCode_append]
    refine ⟨following, count, (copy_never_writes mid 6#5 (.inl rfl)).trans prior.limit,
      (copy_never_writes mid 7#5 (.inr (.inl rfl))).trans prior.source,
      (copy_never_writes mid 29#5 (.inr (.inr rfl))).trans prior.buffer, ?_, ?_, path⟩
    · intro i inside
      change out.mem.read8 _ = _
      rw [write, read8_write8]
      by_cases same : i = n
      · subst i
        rw [if_pos rfl]
      · have distinct : cpu.reg 29#5 + BitVec.ofNat 64 i ≠ cpu.reg 29#5 + BitVec.ofNat 64 n :=
          fun hit => same ((same_offset (by omega) (by omega)).mp hit)
        rw [if_neg distinct, prior.bytes i (by omega)]
    · intro p outside
      have distinct : p ≠ cpu.reg 29#5 + BitVec.ofNat 64 n := by
        intro place
        rw [place, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2^64)] at outside
        omega
      change out.mem.cells p = _
      rw [write, cells_write8_outside _ _ _ _ distinct, prior.frame p (by omega)]

theorem copy_tail (base : Addr) (cpu : CPU) (rem : Nat) (short : rem < 136)
    (pc : cpu.pc = base + 0x4a#64) (index : cpu.reg 5#5 = 0#64)
    (limit : cpu.reg 6#5 = BitVec.ofNat 64 rem)
    (separated : ∀ i < rem, 136 ≤ (cpu.reg 7#5 + BitVec.ofNat 64 i - cpu.reg 29#5).toNat) :
    let out := runRoundCode (copyPrefix rem ++ [copyGuard]) cpu
    out.pc = base + 0x62#64 ∧
      (∀ i < rem, out.mem.read8 (cpu.reg 29#5 + BitVec.ofNat 64 i) =
        cpu.mem.read8 (cpu.reg 7#5 + BitVec.ofNat 64 i)) ∧
      (∀ p, rem ≤ (p - cpu.reg 29#5).toNat → out.mem.cells p = cpu.mem.cells p) ∧
      AddressPath base cpu (copyPrefix rem ++ [copyGuard]) := by
  let mid := runRoundCode (copyPrefix rem) cpu
  have copied : CopyState base cpu mid rem rem := copy_prefix base cpu rem short pc index limit separated rem (by omega)
  have taken := copyBranch mid rem rem (by omega) short copied.index copied.limit
  have done : copyGuard.step mid = { mid with pc := base + 0x62#64 } := by
    simp [copyGuard, Op.step, HMACSHA256.RISCV64.Op.step, Instruction.step, taken, copied.pc,
      BitVec.add_assoc]
  have executed : runRoundCode (copyPrefix rem ++ [copyGuard]) cpu = copyGuard.step mid :=
    runRoundCode_append _ _ _
  dsimp only
  rw [executed, done]
  refine ⟨rfl, ?_, ?_, copied.path.append (fragment_path copy_fragments.1 copied.pc)⟩
  · exact copied.bytes
  · exact copied.frame

end Crypto.Keccak256.RISCV64
