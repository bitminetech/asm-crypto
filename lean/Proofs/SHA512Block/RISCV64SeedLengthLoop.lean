import Proofs.SHA512Block.RISCV64SeedLengthStore

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside address_delta)

def runLengthStores (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => lengthRun lengthStore (runLengthStores s n)

def littleSeedLength (s : CPU) : Nat → Arm64.Memory
  | 0 => s.mem
  | n + 1 => storeLengthOctets (littleSeedLength s n) (s.reg 28#5 + BitVec.ofNat 64 n)
    (if n = 1 then 1#8 else 0#8) 0#8

structure LengthLoopView (s out : CPU) (n : Nat) : Prop where
  pc : out.pc = s.pc + (if n < 8 then 0#64 else 24#64)
  index : out.reg 7#5 = BitVec.ofNat 64 7 - BitVec.ofNat 64 n
  upper : out.reg 6#5 = 0#64
  lower : out.reg 5#5 = (256#64) >>> (8 * n)
  pointer : out.reg 28#5 = s.reg 28#5 + BitVec.ofNat 64 n
  memory : out.mem = littleSeedLength s n
  context : out.reg 8#5 = s.reg 8#5
  output : out.reg 9#5 = s.reg 9#5
  buffer : out.reg 18#5 = s.reg 18#5
  stack : out.reg 2#5 = s.reg 2#5

private theorem lengthOctet : ∀ i : Fin 8,
    ((256#64) >>> (8 * i.val)).setWidth 8 = (if i.val = 1 then 1#8 else 0#8) := by decide +kernel

private theorem lengthContinue : ∀ i : Fin 8,
    (0 ≤ (BitVec.ofNat 64 7 - BitVec.ofNat 64 i.val - 1#64).toInt) ↔ i.val + 1 < 8 := by decide +kernel

private theorem lengthIndex (n : Nat) :
    BitVec.ofNat 64 7 - BitVec.ofNat 64 n - 1#64 = BitVec.ofNat 64 7 - BitVec.ofNat 64 (n + 1) := by
  rw [BitVec.ofNat_add, BitVec.sub_sub]

set_option maxRecDepth 8192 in
theorem runLengthStores_effect (s : CPU) (hi : s.reg 6#5 = 0#64) (lo : s.reg 5#5 = 256#64)
    (counter : s.reg 7#5 = 7#64) (n : Nat) (bound : n ≤ 8) :
    LengthLoopView s (runLengthStores s n) n := by
  induction n with
  | zero =>
    refine ⟨?_, ?_, hi, lo, ?_, rfl, rfl, rfl, rfl, rfl⟩
    all_goals simp [runLengthStores]
    exact counter
  | succ n ih =>
    let mid := runLengthStores s n
    have prior := ih (by omega)
    have effect := lengthStore_effect mid
    let i : Fin 8 := ⟨n, by omega⟩
    have write : mid.mem = littleSeedLength s n := prior.memory
    have pointer : mid.reg 28#5 = s.reg 28#5 + BitVec.ofNat 64 n := prior.pointer
    have hi' : mid.reg 6#5 = 0#64 := prior.upper
    have lo' : mid.reg 5#5 = (256#64) >>> (8 * n) := prior.lower
    have index : mid.reg 7#5 = BitVec.ofNat 64 7 - BitVec.ofNat 64 n := prior.index
    have oldpc : mid.pc = s.pc := prior.pc.trans (by simp [show n < 8 by omega])
    change LengthLoopView s (lengthRun lengthStore mid) (n + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, effect.context.trans prior.context, effect.output.trans prior.output,
      effect.buffer.trans prior.buffer, effect.stack.trans prior.stack⟩
    · have branch : (0 ≤ (BitVec.ofNat 64 7 - BitVec.ofNat 64 n - 1#64).toInt) ↔ n + 1 < 8 :=
        by simpa only [i] using lengthContinue i
      rw [effect.pc, oldpc, index]
      simp only [branch]
    · rw [effect.index, index, lengthIndex]
    · rw [effect.upper, hi']; rfl
    · rw [effect.lower, lo', ← BitVec.shiftRight_add, Nat.mul_succ]
    · rw [effect.pointer, pointer, BitVec.add_assoc, BitVec.ofNat_add]
    · have octet : ((256#64) >>> (8 * n)).setWidth 8 = (if n = 1 then 1#8 else 0#8) := by simpa only [i] using lengthOctet i
      rw [effect.memory, write, pointer, hi', lo', octet]
      rfl

end Crypto.SHA512Block.RISCV64
