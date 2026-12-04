import Proofs.AES128GHASH.RISCV64.WriteBack
import Proofs.AES128GHASH.RISCV64.Encoding
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.ARM64.Imported (read8_of_cell)
open EthLib.Base.ByteOrder (ofBE)

def writeResult : List Crypto.AES128CTR.RISCV64.Op :=
  storeOctets 14 10 31 0 8 ++ storeOctets 15 10 31 8 8

private theorem run_append (s : CPU) (a b : List Crypto.AES128CTR.RISCV64.Op) :
    runDecoded (a ++ b) s = runDecoded b (runDecoded a s) := by
  simp only [runDecoded, List.foldl_append]

def outputRegs : List Reg := [1, 2, 3, 4, 8, 9, 10, 14, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

private theorem write_first_keeps (s : CPU) (r : Reg) (kept : r ∈ outputRegs) :
    (runDecoded (storeOctets 14 10 31 0 8) s).reg r = s.reg r := by
  have checked : outputRegs.all (fun r => (storeOctets 14 10 31 0 8).all
      (fun op => decide (op.registerTarget ≠ some r))) = true := by decide +kernel
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op found
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r kept) op found)

theorem write_result_keeps (s : CPU) (r : Reg) (kept : r ∈ outputRegs) :
    (runDecoded writeResult s).reg r = s.reg r := by
  have checked : outputRegs.all (fun r => writeResult.all
      (fun op => decide (op.registerTarget ≠ some r))) = true := by decide +kernel
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op found
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked r kept) op found)

private theorem read_window_eq {before after : Memory} (p : Addr) (n : Nat)
    (same : ∀ i ≤ n, after.read8 (p + BitVec.ofNat 64 i) = before.read8 (p + BitVec.ofNat 64 i)) :
    readBE after p n = readBE before p n := by
  induction n with
  | zero =>
    unfold readBE loadByte
    have first := same 0 (by decide)
    change after.read8 (p + 0#64) = before.read8 (p + 0#64) at first
    simp only [BitVec.add_zero] at first
    rw [first]
  | succ n ih =>
    rw [readBE, readBE, ih (fun i inside => same i (by omega))]
    unfold loadByte
    rw [same (n + 1) (by omega)]

private theorem before_lower_word (p : Addr) (i : Nat) (inside : i < 8) :
    8 ≤ (p + BitVec.ofNat 64 i - (p + 8#64)).toNat := by
  rw [← BitVec.sub_sub, Crypto.ARM64.Imported.address_delta, BitVec.toNat_sub, BitVec.toNat_ofNat]
  change 8 ≤ (2 ^ 64 - 8 + i % 2 ^ 64) % 2 ^ 64
  omega

private theorem outside_lower_word (p target : Addr) (outside : 16 ≤ (target - p).toNat) :
    8 ≤ (target - (p + 8#64)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le]
  · change 8 ≤ (target - p).toNat - 8
    omega
  · rw [BitVec.le_def]
    exact Nat.le_trans (by decide : (8#64).toNat ≤ 16) outside

attribute [local irreducible] runDecoded

theorem write_result_effect (s : CPU) :
    let out := runDecoded writeResult s
    readBE out.mem (s.reg 10#5) 7 = s.reg 14#5 ∧
    readBE out.mem (s.reg 10#5 + 8#64) 7 = s.reg 15#5 ∧
    out.pc = s.pc + 128#64 ∧
    ∀ p, 16 ≤ (p - s.reg 10#5).toNat → out.mem.cells p = s.mem.cells p := by
  let middle := runDecoded (storeOctets 14 10 31 0 8) s
  let out := runDecoded (storeOctets 15 10 31 8 8) middle
  have layout : runDecoded writeResult s = out := by simp only [writeResult, run_append, middle, out]
  have first := store_octets_effect s 14#5 10#5 31#5 0 8 (by decide) (by decide) (by decide) (by decide)
  have second := store_octets_effect middle 15#5 10#5 31#5 8 8 (by decide) (by decide) (by decide) (by decide)
  have ptr : middle.reg 10#5 = s.reg 10#5 := first.pointer
  have keptLow : middle.reg 15#5 = s.reg 15#5 := write_first_keeps s 15#5 (by decide)
  have highWord : readBE middle.mem (s.reg 10#5 + 0#64) 7 = s.reg 14#5 :=
    store_be_readback s 14#5 10#5 31#5 0 (by decide) (by decide) (by decide)
  have lowWord : readBE out.mem (middle.reg 10#5 + 8#64) 7 = middle.reg 15#5 :=
    store_be_readback middle 15#5 10#5 31#5 8 (by decide) (by decide) (by decide)
  rw [layout]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitVec.add_zero] at highWord
    apply Eq.trans _ highWord
    apply read_window_eq
    intro i hi
    apply read8_of_cell
    apply second.frame
    rw [ptr]
    exact before_lower_word _ _ (by omega)
  · rwa [ptr, keptLow] at lowWord
  · rw [show out.pc = middle.pc + 64#64 from second.pc, show middle.pc = s.pc + 64#64 from first.pc,
      BitVec.add_assoc]
    rfl
  · intro p outside
    refine (second.frame p ?_).trans (first.frame p ?_)
    · rw [ptr]
      exact outside_lower_word _ _ outside
    · change 8 ≤ (p - (s.reg 10#5 + 0#64)).toNat
      rw [BitVec.add_zero]
      omega

#print axioms write_result_effect
end AES128GHASH.RV64
