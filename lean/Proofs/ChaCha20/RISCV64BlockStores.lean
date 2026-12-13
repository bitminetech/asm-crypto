import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.RISCV64Finish
import Proofs.ARM64.ImportedCellFrame

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open Crypto.ARM64.Imported (read32_of_cells)

private theorem low32 (w : BitVec 32) : (w.signExtend 64).setWidth 32 = w := by bv_kernel

set_option maxHeartbeats 4500000 in
private theorem feedOne_initial (cpu : CPU) (i : Slot) :
    feedWordValue cpu i =
      ((readWords cpu)[i] +
        (readInitialWords cpu.mem (cpu.reg keyReg) (cpu.reg nonceReg) (cpu.mem.read32 (cpu.reg counterReg)))[i]).toBitVec := by
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [feedWordValue, initialWordLoad, Load.value, readWords, readInitialWords, low32,
      UInt32.toBitVec_add] <;> rfl

def initialReadsOutside (cpu : CPU) : Prop :=
  (∀ i, i < 32 → 64 ≤ (cpu.reg keyReg + BitVec.ofNat 64 i - cpu.reg outputReg).toNat) ∧
  (∀ i, i < 12 → 64 ≤ (cpu.reg nonceReg + BitVec.ofNat 64 i - cpu.reg outputReg).toNat) ∧
  (∀ i, i < 4 → 64 ≤ (cpu.reg counterReg + BitVec.ofNat 64 i - cpu.reg outputReg).toNat)

private theorem relevant_registers :
    ∀ i : Slot, (∀ j : Slot, j ≠ i → slotReg j ≠ slotReg i) ∧
      slotReg i ≠ 7#5 ∧ slotReg i ≠ keyReg ∧ slotReg i ≠ nonceReg ∧
      slotReg i ≠ counterReg ∧ slotReg i ≠ outputReg ∧ slotReg i ≠ 1#5 ∧ slotReg i ≠ 2#5 := by
  decide +kernel

def writtenWord (cpu : CPU) (i : Nat) : BitVec 32 :=
  feedWordValue cpu (Fin.ofNat 16 i)

set_option maxHeartbeats 1300000 in
private theorem loadWord_same (cpu mid : CPU) (i : Slot) (n : Nat) (hn : n ≤ 16)
    (separate : initialReadsOutside cpu)
    (mem : mid.mem = storeWords (cpu.reg outputReg) (writtenWord cpu) cpu.mem n)
    (key : mid.reg keyReg = cpu.reg keyReg)
    (nonce : mid.reg nonceReg = cpu.reg nonceReg)
    (counter : mid.reg counterReg = cpu.reg counterReg)
    (working : mid.reg (slotReg i) = cpu.reg (slotReg i)) :
    feedWordValue mid i = feedWordValue cpu i := by
  have loadSame (r : Reg) (count j : Nat) (inside : 4 * j + 3 < count)
      (base : mid.reg r = cpu.reg r)
      (outside : ∀ k < count, 64 ≤ (cpu.reg r + BitVec.ofNat 64 k - cpu.reg outputReg).toNat) :
      mid.mem.read32 (cpu.reg r + BitVec.ofNat 64 (4 * j)) =
        cpu.mem.read32 (cpu.reg r + BitVec.ofNat 64 (4 * j)) := by
    apply read32_of_cells
    intro k
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, mem]
    apply storeWords_outside _ _ _ _ (by omega)
    exact (show 4 * n ≤ 64 by omega).trans (outside _ (by have := k.isLt; omega))
  have keyWords (j : Nat) (hj : j < 8) :
      mid.mem.read32 (cpu.reg keyReg + BitVec.ofNat 64 (4 * j)) =
        cpu.mem.read32 (cpu.reg keyReg + BitVec.ofNat 64 (4 * j)) :=
    loadSame keyReg 32 j (by omega) key separate.1
  have nonceWords (j : Nat) (hj : j < 3) :
      mid.mem.read32 (cpu.reg nonceReg + BitVec.ofNat 64 (4 * j)) =
        cpu.mem.read32 (cpu.reg nonceReg + BitVec.ofNat 64 (4 * j)) :=
    loadSame nonceReg 12 j (by omega) nonce separate.2.1
  have counterWord : mid.mem.read32 (cpu.reg counterReg) = cpu.mem.read32 (cpu.reg counterReg) := by
    simpa using loadSame counterReg 4 0 (by decide) counter separate.2.2
  have k0 := keyWords 0 (by decide)
  have k1 := keyWords 1 (by decide)
  have k2 := keyWords 2 (by decide)
  have k3 := keyWords 3 (by decide)
  have k4 := keyWords 4 (by decide)
  have k5 := keyWords 5 (by decide)
  have k6 := keyWords 6 (by decide)
  have k7 := keyWords 7 (by decide)
  have n0 := nonceWords 0 (by decide)
  have n1 := nonceWords 1 (by decide)
  have n2 := nonceWords 2 (by decide)
  simp only [feedWordValue, working]
  congr 1
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp (config := { decide := true }) [initialWordLoad, Load.value, key, nonce,
      counter, low32] <;>
    first
    | exact k1
    | exact k2
    | exact k3
    | exact k4
    | exact k5
    | exact k6
    | exact k7
    | exact n1
    | exact n2
    | simpa using k0
    | simpa using n0
    | exact counterWord

set_option maxHeartbeats 3400000 in
theorem feed_prefix (cpu : CPU) (n : Nat) (bounded : n ≤ 16)
    (separate : initialReadsOutside cpu) :
    let out := execute ((List.finRange 16).take n |>.flatMap feedOne) cpu
    out.mem = storeWords (cpu.reg outputReg) (writtenWord cpu) cpu.mem n ∧
      out.pc = cpu.pc + BitVec.ofNat 64 ((((List.finRange 16).take n |>.flatMap feedOne).map Op.width).sum) ∧
      (∀ r, r ≠ 7#5 → (∀ j : Slot, j.val < n → r ≠ slotReg j) → out.reg r = cpu.reg r) := by
  induction n with
  | zero => simp [execute, storeWords]
  | succ n ih =>
    have inside : n < 16 := by omega
    let i : Slot := ⟨n, inside⟩
    let first := (List.finRange 16).take n |>.flatMap feedOne
    let mid := execute first cpu
    have report := ih (by omega)
    change mid.mem = _ ∧ mid.pc = _ ∧ _ at report
    have advance : ((List.finRange 16).take (n + 1)).flatMap feedOne = first ++ feedOne i := by
      rw [List.take_succ_eq_append_getElem (by simpa using inside), List.flatMap_append]
      simp [i, first]
    rw [advance]
    simp only [execute, List.foldl_append]
    change let out := execute (feedOne i) mid; out.mem = _ ∧ out.pc = _ ∧ _
    have retain := report.2.2
    have keep (r : Reg) (h : r ≠ 7#5) (ne : ∀ j : Slot, r ≠ slotReg j) : mid.reg r = cpu.reg r :=
      retain r h (fun j _ => ne j)
    have p := relevant_registers i
    have working : mid.reg (slotReg i) = cpu.reg (slotReg i) :=
      retain _ p.2.1 (fun j before => (p.1 j (by intro h; cases h; exact (Nat.lt_irrefl _) before)).symm)
    have key := keep keyReg (by decide) (fun j => (relevant_registers j).2.2.1.symm)
    have nonce := keep nonceReg (by decide) (fun j => (relevant_registers j).2.2.2.1.symm)
    have counter := keep counterReg (by decide) (fun j => (relevant_registers j).2.2.2.2.1.symm)
    have output := keep outputReg (by decide) (fun j => (relevant_registers j).2.2.2.2.2.1.symm)
    have same := loadWord_same cpu mid i n (by omega) separate report.1 key nonce counter working
    have word : writtenWord cpu n = feedWordValue cpu i := by
      have eq : Fin.ofNat 16 n = i := Fin.ext (Nat.mod_eq_of_lt inside)
      rw [writtenWord, eq]
    have info := feed_one_effect mid i
    refine ⟨?_, ?_, ?_⟩
    · rw [info.1, report.1, output, same, ← word, storeWords]
    · rw [info.2.1, report.2.1, List.map_append, List.sum_append, BitVec.ofNat_add, BitVec.add_assoc]
    · intro r noTemp untouched
      exact (info.2.2 r (untouched i (by exact Nat.lt_succ_self _)) noTemp).trans
        (retain r noTemp (fun j hj => untouched j (by omega)))

theorem feed_effect (cpu : CPU) (separate : initialReadsOutside cpu) :
    let out := execute feedCode cpu
    out.mem = storeWords (cpu.reg outputReg) (writtenWord cpu) cpu.mem 16 ∧
      out.pc = cpu.pc + 200#64 ∧
      (∀ r, r ≠ 7#5 → (∀ j : Slot, r ≠ slotReg j) → out.reg r = cpu.reg r) := by
  have all : ((List.finRange 16).take 16).flatMap feedOne = feedCode := by decide +kernel
  have width : BitVec.ofNat 64 (feedCode.map Op.width).sum = 200#64 := by decide +kernel
  have h := feed_prefix cpu 16 (by decide) separate
  rw [all, width] at h
  exact ⟨h.1, h.2.1, fun r tmp other => h.2.2 r tmp (fun j _ => other j)⟩

theorem feed_serialized (cpu : CPU) (separate : initialReadsOutside cpu) :
    readBytes (execute feedCode cpu).mem (cpu.reg outputReg) 64 =
      EthLib.Cryptography.ChaCha20Poly1305.serializeState
        (Vector.zipWith (· + ·) (readWords cpu)
          (readInitialWords cpu.mem (cpu.reg keyReg) (cpu.reg nonceReg) (cpu.mem.read32 (cpu.reg counterReg)))) := by
  apply read_serialized
  intro i
  rw [(feed_effect cpu separate).1, storeWords_read _ _ _ _ (by decide) _ i.isLt]
  have eq : Fin.ofNat 16 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [writtenWord, eq]
  change _ = (Vector.zipWith (· + ·) (readWords cpu)
    (readInitialWords cpu.mem (cpu.reg keyReg) (cpu.reg nonceReg) (cpu.mem.read32 (cpu.reg counterReg))))[i.val].toBitVec
  rw [Vector.getElem_zipWith]
  exact feedOne_initial cpu i

end Crypto.ChaCha20.RISCV64
