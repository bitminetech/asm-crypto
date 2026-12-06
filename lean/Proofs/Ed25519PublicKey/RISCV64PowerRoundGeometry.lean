import Proofs.Ed25519PublicKey.RISCV64PowerSavedFrame

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction)
open Crypto.Poly1305.RISCV64 (Op execute execute_append execute_keeps_register)

theorem evenPlus (pc delta : Addr) (hp : pc.toNat % 2 = 0)
    (hd : delta.toNat % 2 = 0) : (pc + delta).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

private theorem squareLink (s : CPU) : (powerSquareEntry s).reg 1#5 = s.pc + 10#64 := by
  simp (config := {decide := true}) [powerSquareEntry, squareCall, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem productLink (s : CPU) : (powerProductEntry s).reg 1#5 = s.pc + 10#64 := by
  simp (config := {decide := true}) [powerProductEntry, productCall, execute, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem counterSaved : fieldKeeps 9#5 := by decide

private theorem squareCounter (s : CPU) : (powerSquareEntry s).reg 9#5 = s.reg 9#5 :=
  execute_keeps_register squareCall s 9#5 (by decide +kernel)

private theorem productCounter (s : CPU) : (powerProductEntry s).reg 9#5 = s.reg 9#5 :=
  execute_keeps_register productCall s 9#5 (by decide +kernel)

set_option maxRecDepth 8192 in
def checkedPowerRoundGeometry (s : CPU) (i : Fin 255)
    (index : s.reg 9#5 = BitVec.ofNat 64 i.val) (pcEven : s.pc.toNat % 2 = 0) :
    PowerRoundGeometry s := by
  have squareEven : ((powerSquareEntry s).reg 1#5).toNat % 2 = 0 := by
    rw [squareLink]
    exact evenPlus _ _ pcEven (by decide)
  have square := field_result .mul (powerSquareEntry s) squareEven
  have squarePC : (powerSquared s).pc = s.pc + 10#64 := square.pc.trans (squareLink s)
  have probe := exponentProbe_effect (powerSquared s)
  have productEven (bit : exponentBit (powerSquared s) = true) :
      ((powerProductEntry (powerProbeResult s)).reg 1#5).toNat % 2 = 0 := by
    rw [productLink, show (powerProbeResult s).pc = _ from probe.pc, if_pos bit, squarePC, BitVec.add_assoc, BitVec.add_assoc]
    exact evenPlus _ _ pcEven (by decide)
  have squareIndex : (powerSquared s).reg 9#5 = s.reg 9#5 :=
    (square.registers _ counterSaved).trans (squareCounter s)
  have probedIndex : (powerProbeResult s).reg 9#5 = s.reg 9#5 :=
    probe.counter.trans squareIndex
  refine ⟨squareEven, productEven, i, ?_⟩
  rw [← index]
  unfold powerSelected
  split
  · rename_i bit
    have product := field_result .mul (powerProductEntry (powerProbeResult s)) (productEven bit)
    exact (product.registers _ counterSaved).trans ((productCounter _).trans probedIndex)
  · exact probedIndex

set_option maxRecDepth 8192 in
theorem powerSelected_pc (s : CPU) (g : PowerRoundGeometry s) :
    (powerSelected s).pc = s.pc + 44#64 := by
  have square := field_result .mul (powerSquareEntry s) g.squareEven
  have pc : (powerSquared s).pc = s.pc + 10#64 := square.pc.trans (squareLink s)
  have probe := exponentProbe_effect (powerSquared s)
  unfold powerSelected
  by_cases bit : exponentBit (powerSquared s) = true
  · rw [if_pos bit]
    have product := field_result .mul (powerProductEntry (powerProbeResult s)) (g.productEven bit)
    have resultPC : (powerProduct (powerProbeResult s)).pc = (powerProbeResult s).pc + 10#64 :=
      product.pc.trans (productLink _)
    rw [resultPC, show (powerProbeResult s).pc = _ from probe.pc, pc, if_pos bit]
    simp only [BitVec.add_assoc]
    rfl
  · rw [if_neg bit, show (powerProbeResult s).pc = _ from probe.pc, pc, if_neg bit]
    simp only [BitVec.add_assoc]
    rfl

private theorem previousIndex : ∀ i : Fin 255, 0 < i.val →
    BitVec.ofNat 64 i.val - 1#64 = BitVec.ofNat 64 (i.val - 1) := by
  intro i positive
  exact BitVec.ofNat_sub_ofNat_of_le _ _ (by decide) (by omega)

set_option maxRecDepth 8192 in
theorem powerLoop_control (s : CPU) (pcEven : s.pc.toNat % 2 = 0)
    (startIndex : s.reg 9#5 = 254#64) (n : Nat) (bound : n < 255) :
    (powerLoop s n).pc = s.pc ∧ (powerLoop s n).reg 9#5 = BitVec.ofNat 64 (254 - n) := by
  induction n with
  | zero => exact ⟨rfl, startIndex⟩
  | succ n ih =>
    let t := powerLoop s n
    let i : Fin 255 := ⟨254 - n, by omega⟩
    have earlier := ih (by omega)
    have index : t.reg 9#5 = BitVec.ofNat 64 i.val := earlier.2
    have even : t.pc.toNat % 2 = 0 := by rw [earlier.1]; exact pcEven
    let g := checkedPowerRoundGeometry t i index even
    have next := exponentAdvance_effect (powerSelected t) i g.indexReg
    have positive : 0 < i.val := by dsimp [i]; omega
    change (exponentAdvance (powerSelected t)).pc = s.pc ∧
      (exponentAdvance (powerSelected t)).reg 9#5 = BitVec.ofNat 64 (254 - (n + 1))
    refine ⟨?_, ?_⟩
    · rw [next.1, if_pos positive, powerSelected_pc t g, BitVec.add_assoc,
        show 44#64 + (-44#64) = 0#64 by decide +kernel, BitVec.add_zero]
      exact earlier.1
    · rw [next.2.1, previousIndex i positive]
      congr 1

set_option maxRecDepth 8192 in
def powerLoop_roundGeometry (s : CPU) (pcEven : s.pc.toNat % 2 = 0)
    (startIndex : s.reg 9#5 = 254#64) (n : Nat) (bound : n < 255) :
    PowerRoundGeometry (powerLoop s n) := by
  have control := powerLoop_control s pcEven startIndex n bound
  exact checkedPowerRoundGeometry _ ⟨254 - n, by omega⟩ control.2 (by rw [control.1]; exact pcEven)

private theorem powerSnapshotStart_pc (s : CPU) : (powerSnapshotStart s).pc = s.pc + 32#64 := by
  have save : (powerEntrySaved s).pc = s.pc + 28#64 :=
    (Crypto.Poly1305.RISCV64.caller_enter_execution s 64).2.1
  change (powerEntrySaved s).pc + 2#64 + 2#64 = _
  rw [save]
  simp only [BitVec.add_assoc]
  rfl

private theorem snapshotFour_pc (s : CPU) :
    (execute (snapshotCode 11#5 0 4) s).pc = s.pc + 24#64 := by
  change s.pc + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 + 4#64 + 2#64 = _
  simp only [BitVec.add_assoc]
  rfl

private theorem powerAccumulatorSet_control (s : CPU) :
    (execute powerSetAccumulator s).pc = s.pc + 14#64 ∧
      (execute powerSetAccumulator s).reg 9#5 = 254#64 := by
  simp (config := {decide := true}) [powerSetAccumulator, execute, Op.step, Crypto.SHA512Block.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.store, CPU.reg, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]

theorem powerEntryShape (s : CPU) : powerEntered s =
    execute powerSetAccumulator (execute (snapshotCode 11#5 0 4) (powerSnapshotStart s)) := by
  have code : powerEntryCode = Crypto.Poly1305.RISCV64.callerEnter 64 ++ powerEntryArgs ++
      snapshotCode 11#5 0 4 ++ powerSetAccumulator := rfl
  rw [powerEntered, code, execute_append, execute_append, execute_append]
  rfl

theorem powerEntered_control (s : CPU) :
    (powerEntered s).pc = s.pc + 70#64 ∧ (powerEntered s).reg 9#5 = 254#64 := by
  rw [powerEntryShape]
  have ready := powerAccumulatorSet_control (execute (snapshotCode 11#5 0 4) (powerSnapshotStart s))
  refine ⟨?_, ready.2⟩
  rw [ready.1, snapshotFour_pc, powerSnapshotStart_pc]
  simp only [BitVec.add_assoc]
  rfl

def powerEntered_roundGeometry (s : CPU) (pcEven : s.pc.toNat % 2 = 0) (n : Nat) (bound : n < 255) :
    PowerRoundGeometry (powerLoop (powerEntered s) n) := by
  have entered := powerEntered_control s
  have even : (powerEntered s).pc.toNat % 2 = 0 := by
    rw [entered.1]
    exact evenPlus _ _ pcEven (by decide)
  exact powerLoop_roundGeometry (powerEntered s) even entered.2 n bound

end Crypto.Ed25519.PublicKey.RISCV64
