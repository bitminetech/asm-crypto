import Proofs.Keccak256.RISCV64Permutation
import Proofs.Keccak256.BlockWords

namespace Crypto.Keccak256.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg)
open Crypto.ARM64.Imported (write64_cells_outside address_delta)
open EthLib.Cryptography.Hash.Keccak

def absorbCycle : List Op :=
  [.core (.scalar ⟨.add 30#5 7#5 5#5, 4⟩),
   .core (.scalar ⟨.load .double 31#5 30#5 0#64, 4⟩),
   .core (.scalar ⟨.add 30#5 2#5 5#5, 4⟩),
   .core (.scalar ⟨.load .double 15#5 30#5 0#64, 4⟩),
   .core (.scalar ⟨.xor 15#5 15#5 31#5, 4⟩),
   .core (.scalar ⟨.store .double 15#5 30#5 0#64, 4⟩),
   .core (.scalar ⟨.addi 5#5 5#5 8#64, 2⟩),
   .core (.scalar ⟨.branch .ltu 5#5 28#5 0xffffffffffffffe6#64, 4⟩)]

theorem absorbCycle_decoded :
    [0x8c, 0x90, 0x94, 0x98, 0x9c, 0xa0, 0xa4, 0xa6].map decodeAt =
      absorbCycle.map some := by decide +kernel

private theorem absorbCycle_keeps (cpu : CPU) (r : Reg)
    (h : r = 2#5 ∨ r = 7#5 ∨ r = 28#5) :
    (runRoundCode absorbCycle cpu).reg r = cpu.reg r := by
  apply runRoundCode_register
  have check : absorbCycle.all (fun op => decide (op.destination ≠ some r)) = true := by
    rcases h with rfl | rfl | rfl <;> decide +kernel
  exact fun instruction present => of_decide_eq_true (List.all_eq_true.mp check instruction present)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1200000 in
theorem absorb_cycle (base : Addr) (cpu : CPU) (n : Nat) (within : n < 17)
    (pc : cpu.pc = base + 0x8c#64) (index : cpu.reg 5#5 = BitVec.ofNat 64 (8 * n))
    (rate : cpu.reg 28#5 = 136#64) :
    let out := runRoundCode absorbCycle cpu
    let dst := wordAddress (cpu.reg 2#5) n
    let src := wordAddress (cpu.reg 7#5) n
    out.pc = base + (if n + 1 < 17 then 0x8c else 0xaa) ∧
    out.reg 5#5 = BitVec.ofNat 64 (8 * (n + 1)) ∧
    out.mem = cpu.mem.write64 dst (cpu.mem.read64 dst ^^^ cpu.mem.read64 src) := by
  have increment : BitVec.ofNat 64 (8 * n) + 8#64 = BitVec.ofNat 64 (8 * (n + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have branch : (BitVec.ofNat 64 (8 * (n + 1))).ult 136#64 = decide (n + 1 < 17) := by
    rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 8 * (n + 1) < 2^64)]
    by_cases next : n + 1 < 17
    · simp [next, show 8 * (n + 1) < 136 by omega]
    · simp [next, show ¬8 * (n + 1) < 136 by omega]
  simp (config := { decide := true }) [runRoundCode, absorbCycle, Op.step, HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, pc, index, rate, increment, branch, wordAddress, BitVec.add_assoc]
  split <;> simp_all (config := { decide := true }) [BitVec.add_assoc, Crypto.RISCV64.CPU.reg,
    Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.write]

def absorbPrefix : Nat → List Op
  | 0 => []
  | n + 1 => absorbPrefix n ++ absorbCycle

theorem absorb_fragment : checkFragment 0x8c absorbCycle = true := by decide +kernel

structure AbsorbState (base : Addr) (cpu out : CPU) (n : Nat) : Prop where
  pc : out.pc = base + (if n < 17 then 0x8c else 0xaa)
  index : out.reg 5#5 = BitVec.ofNat 64 (8 * n)
  stack : out.reg 2#5 = cpu.reg 2#5
  source : out.reg 7#5 = cpu.reg 7#5
  rate : out.reg 28#5 = 136#64
  lanes : ∀ i < 25, out.mem.read64 (wordAddress (cpu.reg 2#5) i) =
    cpu.mem.read64 (wordAddress (cpu.reg 2#5) i) ^^^
      (if i < n then cpu.mem.read64 (wordAddress (cpu.reg 7#5) i) else 0#64)
  frame : ∀ p, 8 * n ≤ (p - cpu.reg 2#5).toNat → out.mem.cells p = cpu.mem.cells p
  path : AddressPath base cpu (absorbPrefix n)

theorem absorb_prefix (base : Addr) (cpu : CPU) (pc : cpu.pc = base + 0x8c#64)
    (index : cpu.reg 5#5 = 0#64) (rate : cpu.reg 28#5 = 136#64)
    (separated : ∀ i < 17, ∀ j : Fin 8,
      136 ≤ (wordAddress (cpu.reg 7#5) i + BitVec.ofNat 64 j.val - cpu.reg 2#5).toNat)
    (n : Nat) (within : n ≤ 17) :
    AbsorbState base cpu (runRoundCode (absorbPrefix n) cpu) n := by
  induction n with
  | zero =>
    refine ⟨pc, index, rfl, rfl, rate, ?_, fun _ _ => rfl, .nil cpu⟩
    intro i _
    simp [absorbPrefix, runRoundCode]
  | succ n ih =>
    let middle := runRoundCode (absorbPrefix n) cpu
    have current : AbsorbState base cpu middle n := ih (by omega)
    have atLoop : middle.pc = base + 0x8c#64 := by simpa [show n < 17 by omega] using current.pc
    obtain ⟨following, next, store⟩ :=
      absorb_cycle base middle n (by omega) atLoop current.index current.rate
    let out := runRoundCode absorbCycle middle
    let write := wordAddress (cpu.reg 2#5) n
    let read := wordAddress (cpu.reg 7#5) n
    have inputWord : middle.mem.read64 read = cpu.mem.read64 read := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      exact current.frame _ (Nat.le_trans (by omega : 8 * n ≤ 136) (separated n (by omega) j))
    have initialWord : middle.mem.read64 write = cpu.mem.read64 write := by
      simpa [write, BitVec.xor_zero] using current.lanes n (by omega)
    have memory : out.mem = middle.mem.write64 write (cpu.mem.read64 write ^^^ cpu.mem.read64 read) := by
      simpa only [current.stack, current.source, write, read, inputWord, initialWord] using store
    have path : AddressPath base cpu (absorbPrefix (n + 1)) :=
      current.path.append (fragment_path absorb_fragment atLoop)
    rw [absorbPrefix, runRoundCode_append]
    refine ⟨following, next, (absorbCycle_keeps middle 2#5 (.inl rfl)).trans current.stack,
      (absorbCycle_keeps middle 7#5 (.inr (.inl rfl))).trans current.source,
      (absorbCycle_keeps middle 28#5 (.inr (.inr rfl))).trans current.rate, ?_, ?_, path⟩
    · intro i inside
      change out.mem.read64 _ = _
      rw [memory]
      change (middle.mem.write64 (wordAddress (cpu.reg 2#5) n) _).read64 _ = _
      rw [readWord_write_word _ _ _ (by omega : i < 50) (by omega : n < 50)]
      by_cases same : i = n
      · subst i
        simp [write, read]
      · rw [if_neg same, current.lanes i inside]
        by_cases earlier : i < n
        · rw [if_pos earlier, if_pos (by omega : i < n + 1)]
        · rw [if_neg earlier, if_neg (by omega : ¬ i < n + 1)]
    · intro p outside
      change out.mem.cells p = _
      rw [memory]
      have far : 8 ≤ (p - write).toNat := by
        by_contra! close
        let distance := (p - write).toNat
        have address : cpu.reg 2#5 + BitVec.ofNat 64 (8 * n + distance) = p := by
          rw [BitVec.ofNat_add, ← BitVec.add_assoc]
          exact Crypto.ARM64.Imported.address_reconstruct write p
        rw [← address, address_delta, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by change distance < 8 at close; omega)] at outside
        omega
      exact (write64_cells_outside _ _ _ _ far).trans (current.frame p (by omega))

end Crypto.Keccak256.RISCV64
