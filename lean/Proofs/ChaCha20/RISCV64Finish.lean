import Proofs.ChaCha20.KernelBV
import Proofs.ChaCha20.RISCV64Initialize

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Instruction)
open EthLib.Cryptography.ChaCha20Poly1305 (State)

private def scalar (op : Crypto.RISCV64.Op) (n : Nat) : Op := .core (.scalar ⟨op, n⟩)

def feedStart : Nat := 0x2e2
def restoreStart : Nat := 0x3a4

def initialWordLoad (i : Slot) : Option Load :=
  match i.val with
  | 0 => some (.constant 7#5 0x61708000#64 (-1947#64))
  | 1 => some (.constant 7#5 0x33206000#64 0x46e#64)
  | 2 => some (.constant 7#5 0x79623000#64 (-718#64))
  | 3 => some (.constant 7#5 0x6b206000#64 0x574#64)
  | 12 => none
  | n =>
    if n < 12 then some (.word 7#5 keyReg (BitVec.ofNat 64 (4 * (n - 4))) 4)
    else some (.word 7#5 nonceReg (BitVec.ofNat 64 (4 * (n - 13))) 4)

def feedSource (i : Slot) : Reg := if i.val = 12 then counterReg else 7#5

def feedWordValue (cpu : CPU) (i : Slot) : BitVec 32 :=
  (cpu.reg (slotReg i)).setWidth 32 +
    ((initialWordLoad i).map (Load.value cpu) |>.getD (cpu.reg counterReg)).setWidth 32

def feedWrite (i : Slot) : List Op :=
  let dst := slotReg i
  let addWidth := if i.val = 12 then 2 else 4
  let storeWidth := if 8 ≤ dst.toNat ∧ dst.toNat < 16 then 2 else 4
  [scalar (.addw dst dst (feedSource i)) addWidth,
   scalar (.store .word dst outputReg (BitVec.ofNat 64 (4 * i.val))) storeWidth]

def feedOne (i : Slot) : List Op :=
  ((initialWordLoad i).map Load.instructions).getD [] ++ feedWrite i

def feedCode : List Op := (List.finRange 16).flatMap feedOne

def restoreSlot (i : Nat) : Op :=
  scalar (.load .double (stackWord i) 2#5 (BitVec.ofNat 64 (8 * i))) 2

def restoreCode : List Op :=
  (List.range 12).map restoreSlot ++ [scalar (.addi 2#5 2#5 96#64) 2, scalar .ret 2]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 18000000 in
theorem finish_decoded :
    (blockCode.map fun sites => (sites.filter fun (off, _) => feedStart ≤ off).map Prod.snd) =
      some (feedCode ++ restoreCode) := by decide +kernel

private theorem tempDistinct :
    (∀ i : Slot, slotReg i ≠ 0#5 ∧ slotReg i ≠ 7#5 ∧ slotReg i ≠ outputReg) ∧
    (7#5 : Reg) ≠ outputReg := by decide +kernel

private theorem loads_seven : ∀ i : Slot, ((initialWordLoad i).map Load.destination) =
    if i.val = 12 then none else some 7#5 := by decide +kernel

private theorem load_absent : ∀ i : Slot, (initialWordLoad i).isNone = (i.val == 12) :=
  by decide +kernel

private theorem run_append (a b : List Op) (cpu : CPU) :
    execute (a ++ b) cpu = execute b (execute a cpu) := by
  simp only [execute, List.foldl_append]

private theorem low32 (w : BitVec 32) : (w.signExtend 64).setWidth 32 = w := by bv_kernel

set_option maxHeartbeats 3500000 in
theorem feed_one_effect (cpu : CPU) (i : Slot) :
    let out := execute (feedOne i) cpu
    out.mem = cpu.mem.write32 (wordAddress (cpu.reg outputReg) i.val) (feedWordValue cpu i) ∧
    out.pc = cpu.pc + BitVec.ofNat 64 (((feedOne i).map Op.width).sum) ∧
    (∀ r, r ≠ slotReg i → r ≠ 7#5 → out.reg r = cpu.reg r) := by
  let a := execute (((initialWordLoad i).map Load.instructions).getD []) cpu
  have r0 := (tempDistinct.1 i).1
  have r7 := (tempDistinct.1 i).2.1
  have rOut := (tempDistinct.1 i).2.2
  have grants :
      a.mem = cpu.mem ∧ a.reg (slotReg i) = cpu.reg (slotReg i) ∧
      a.reg outputReg = cpu.reg outputReg ∧
      a.reg (feedSource i) = ((initialWordLoad i).map (Load.value cpu)).getD (cpu.reg counterReg) ∧
      (∀ r, r ≠ 7#5 → a.reg r = cpu.reg r) ∧
      a.pc = cpu.pc + BitVec.ofNat 64 ((((initialWordLoad i).map Load.instructions).getD []).map Op.width).sum := by
    have eq := loads_seven i
    have absent := load_absent i
    cases h : initialWordLoad i with
    | none =>
      have counter : i.val = 12 := by simpa [h] using absent.symm
      simp [a, h, execute, feedSource, counter]
    | some op =>
      have notCounter : i.val ≠ 12 := by simp [h] at absent; exact absent
      have dst : op.destination = 7#5 := by simpa [h, notCounter] using eq
      have exec : a = (cpu.advance op.bytes).put 7#5 (op.value cpu) := by
        simp only [a, h, Option.map_some, Option.getD_some]
        exact (load_step op cpu (by rw [dst]; decide)).trans (by rw [dst])
      have same (r : Reg) (different : r ≠ 7#5) : a.reg r = cpu.reg r := by
        rw [exec, Crypto.RISCV64.reg_put, if_neg different, Crypto.RISCV64.reg_advance]
        split
        · rename_i h
          rw [h, Crypto.RISCV64.reg_zero]
        · rfl
      refine ⟨by rw [exec]; rfl, same _ r7, same _ (Ne.symm tempDistinct.2), ?_, same, ?_⟩
      · simp (config := { decide := true }) [exec, h, feedSource, notCounter]
      · rw [exec, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance]
        cases op <;> rfl
  rw [feedOne, run_append]
  change (execute (feedWrite i) a).mem = _ ∧ _
  let addWidth := if i.val = 12 then 2 else 4
  let storeWidth := if 8 ≤ (slotReg i).toNat ∧ (slotReg i).toNat < 16 then 2 else 4
  let sum := (a.reg (slotReg i)).setWidth 32 + (a.reg (feedSource i)).setWidth 32
  let b := (a.advance addWidth).put (slotReg i) (sum.signExtend 64)
  have executed : execute (feedWrite i) a =
      (b.advance storeWidth).write
        (b.mem.write32 (wordAddress (b.reg outputReg) i.val) ((b.reg (slotReg i)).setWidth 32)) := rfl
  rw [executed]
  have r0' : slotReg i ≠ 0 := r0
  have keep (r : Reg) (other : r ≠ slotReg i) : b.reg r = a.reg r := by
    rw [show b = (a.advance addWidth).put (slotReg i) (sum.signExtend 64) from rfl,
      Crypto.RISCV64.reg_put, if_neg other, Crypto.RISCV64.reg_advance]
    split
    · rename_i h
      rw [h]
      rfl
    · rfl
  have atDst : b.reg (slotReg i) = sum.signExtend 64 := by
    simp only [b, Crypto.RISCV64.reg_put, if_neg r0', if_true]
  have mem : b.mem = a.mem := rfl
  refine ⟨?_, ?_, ?_⟩
  · change b.mem.write32 _ _ = _
    rw [keep outputReg rOut.symm, atDst, low32, mem, grants.1, grants.2.2.1]
    simp only [sum, grants.2.1, grants.2.2.2.1, feedWordValue]
  · change b.pc + BitVec.ofNat 64 storeWidth = _
    rw [show b.pc = a.pc + BitVec.ofNat 64 addWidth from rfl, grants.2.2.2.2.2]
    simp only [feedOne, feedWrite, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.ofNat_add,
      BitVec.add_assoc]
    rfl
  · intro r nonDest nonTemp
    change b.reg r = _
    exact (keep r nonDest).trans (grants.2.2.2.2.1 r nonTemp)

end Crypto.ChaCha20.RISCV64
