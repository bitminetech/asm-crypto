import Proofs.SHA512Block.ARM64SeedZeroLoop
import Proofs.ARM64.ImportedTailCopy

namespace Crypto.SHA512OneShot.ARM64

open Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded canWrite_write8 canRead_write8 read8_write8 cells_write8_outside
  byte128_address_inj address_delta)
open Crypto.Reference.SHA512Block (Word)

structure ZeroPrefixView (s out : Arm64.State) (start n : Nat) : Prop where
  pc : out.pc = s.pc
  cursor : out.readReg64 .x10 = BitVec.ofNat 64 (start + n)
  buffer : out.readReg64 .x21 = s.readReg64 .x21
  count : out.readReg64 .x9 = s.readReg64 .x9
  context : out.readReg64 .x19 = s.readReg64 .x19
  target : out.readReg64 .x20 = s.readReg64 .x20
  stack : out.sp = s.sp
  status : out.status = s.status
  canRead : ∀ p n, s.mem.canRead p n = true → out.mem.canRead p n = true
  canWrite : ∀ p n, out.mem.canWrite p n = s.mem.canWrite p n
  zeroed : ∀ i, start ≤ i → i < start + n → out.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i) = 0#8
  outside : ∀ p, (p - s.readReg64 .x21).toNat < start ∨ start + n ≤ (p - s.readReg64 .x21).toNat →
    out.mem.cells p = s.mem.cells p

private theorem test_reg (s : Arm64.State) (i : Fin 129)
    (index : s.readReg64 .x10 = BitVec.ofNat 64 i.val) (reg : Arm64.Reg) :
    (runDecoded zeroTestCode s).readReg64 reg = s.readReg64 reg := by
  have test := zeroTest_effect s i index
  unfold Arm64.State.readReg64
  cases reg <;> simp [test.stack, test.regs]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem zeroPrefix_effect (s : Arm64.State) (start n : Nat) (first : s.readReg64 .x10 = BitVec.ofNat 64 start)
    (write : ∀ i, start ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (bound : start + n ≤ 128) : ZeroPrefixView s (seedZeroPrefix s n) start n := by
  induction n with
  | zero =>
    exact ⟨rfl, first, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ h => h, fun _ _ => rfl,
      fun _ lo hi => False.elim (by omega), fun _ _ => rfl⟩
  | succ n ih =>
    let mid := seedZeroPrefix s n
    let i : Fin 129 := ⟨start + n, by omega⟩
    let tested := runDecoded zeroTestCode mid
    have prior := ih (by omega)
    have test := zeroTest_effect mid i prior.cursor
    have regs (r : Arm64.Reg) := test_reg mid i prior.cursor r
    have addr : tested.readReg64 .x21 + tested.readReg64 .x10 = s.readReg64 .x21 + BitVec.ofNat 64 (start + n) := by
      rw [regs .x21, regs .x10, prior.buffer, prior.cursor]
    have store := zeroByte_effect tested (by rw [addr, test.mem, prior.canWrite]; exact write _ (by omega) (by omega))
    have stored := store.mem
    rw [addr, test.mem] at stored
    change ZeroPrefixView s (runDecoded zeroByteCode tested) start (n + 1)
    refine ⟨?_, ?_, store.buffer.trans ((regs .x21).trans prior.buffer),
      store.count.trans ((regs .x9).trans prior.count),
      store.context.trans ((regs .x19).trans prior.context),
      store.output.trans ((regs .x20).trans prior.target),
      store.stack.trans (test.stack.trans prior.stack), store.status.trans (test.status.trans prior.status), ?_, ?_, ?_, ?_⟩
    · rw [store.pc, test.pc, if_neg (show i.val ≠ 128 by dsimp [i]; omega), BitVec.add_sub_cancel, prior.pc]
    · rw [store.cursor, regs .x10, prior.cursor, ← BitVec.ofNat_add, Nat.add_assoc]
    · intro p width readable
      rw [stored]
      exact canRead_write8 _ _ _ _ _ (prior.canRead p width readable)
    · intro p width
      rw [stored, canWrite_write8, prior.canWrite]
    · intro j lo hi
      rw [stored, read8_write8]
      by_cases last : j = start + n
      · rw [last, if_pos rfl]
        rfl
      · have distinct : s.readReg64 .x21 + BitVec.ofNat 64 j ≠
            s.readReg64 .x21 + BitVec.ofNat 64 (start + n) := fun same => last ((byte128_address_inj (s.readReg64 .x21)
          ⟨j, by omega⟩ ⟨start + n, by omega⟩).mp same)
        rw [if_neg distinct]
        exact prior.zeroed j lo (by omega)
    · intro p outside
      rw [stored]
      have distinct : p ≠ s.readReg64 .x21 + BitVec.ofNat 64 (start + n) := by
        intro equal
        rw [equal, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : start + n < 2 ^ 64)] at outside
        omega
      exact (cells_write8_outside _ _ _ _ distinct).trans (prior.outside p (by omega))

end Crypto.SHA512OneShot.ARM64
