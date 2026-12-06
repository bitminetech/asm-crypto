import Proofs.SHA512Block.RISCV64SeedLength
import Proofs.SHA512Block.SeedPadding

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.ARM64.Imported (address_delta read8_of_cell read8_write8 cells_write8_outside)
open Crypto.SHA512Block (paddedSeed)

def afterSeedZeroPad (s : CPU) := runSeedZeroPad (execute seedFinalPrefix s) 95

def zeroPaddedByte (seed : Vector UInt8 32) (i : Nat) : BitVec 8 :=
  if i < 32 then seed[i]!.toBitVec else if i = 32 then 128#8 else 0#8

structure SeedZeroPadded (s out : CPU) (seed : Vector UInt8 32) : Prop where
  bytes : ∀ i : Fin 128, out.mem.read8 (seedBuffer s + BitVec.ofNat 64 i.val) = zeroPaddedByte seed i.val
  frame : ∀ p, (p - seedBuffer s).toNat < 32 ∨ 128 ≤ (p - seedBuffer s).toNat →
    out.mem.cells p = s.mem.cells p
  pc : out.pc = s.pc + 34#64
  context : out.reg 8#5 = s.reg 10#5
  output : out.reg 9#5 = s.reg 11#5
  buffer : out.reg 18#5 = seedBuffer s
  index : out.reg 5#5 = 128#64
  limit : out.reg 28#5 = 128#64
  stack : out.reg 2#5 = s.reg 2#5

private theorem bufferAddress (s : CPU) (i : Fin 128) :
    (seedBuffer s + BitVec.ofNat 64 i.val - seedBuffer s).toNat = i.val := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]

attribute [local irreducible] runSeedZeroPad execute

set_option maxRecDepth 8192 in
theorem zeroPad_exact (s : CPU) (seed : Vector UInt8 32)
    (count : s.mem.read64 (s.reg 10#5 + 64#64) = 32#64)
    (copied : ∀ i : Fin 32, s.mem.read8 (seedBuffer s + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec) :
    SeedZeroPadded s (afterSeedZeroPad s) seed := by
  let initial := execute seedFinalPrefix s
  let done := afterSeedZeroPad s
  have head := seedFinalPrefix_effect s count
  have pad := runSeedZeroPad_result initial head.index head.limit 95 (by decide)
  have target : initial.reg 18#5 = seedBuffer s := head.buffer
  have pc : done.pc = s.pc + 34#64 := pad.pc.trans head.pc
  have keep (p : Addr) (condition : (p - seedBuffer s).toNat < 33 ∨ 128 ≤ (p - seedBuffer s).toNat) :
      done.mem.cells p = initial.mem.cells p := pad.outside p (by rw [target]; exact condition)
  refine ⟨?_, ?_, pc, pad.context.trans head.context, pad.output.trans head.output,
    pad.buffer.trans target, pad.index, pad.limit.trans head.limit, pad.stack.trans head.stack⟩
  · intro i
    by_cases early : i.val < 33
    · have before := keep (seedBuffer s + BitVec.ofNat 64 i.val) (.inl (by rw [bufferAddress]; exact early))
      rw [read8_of_cell _ before, show initial.mem = _ from head.memory, read8_write8]
      by_cases marker : i.val = 32
      · simp [marker, zeroPaddedByte]
      · have small : i.val < 32 := by omega
        have ne : seedBuffer s + BitVec.ofNat 64 i.val ≠ seedBuffer s + 32#64 := by
          intro eq
          have old := bufferAddress s i
          rw [eq, address_delta] at old
          exact marker old.symm
        have byte := copied ⟨i.val, small⟩
        simpa [zeroPaddedByte, small, ne] using byte
    · have trailing : 33 ≤ i.val := by omega
      have zero : done.mem.read8 (initial.reg 18#5 + BitVec.ofNat 64 i.val) = 0#8 :=
        pad.zeroed i.val trailing (by have := i.isLt; omega)
      rw [target] at zero
      rw [zero]
      simp [zeroPaddedByte, show ¬i.val < 32 by omega, show i.val ≠ 32 by omega]
  · intro p away
    have outside : (p - seedBuffer s).toNat < 33 ∨ 128 ≤ (p - seedBuffer s).toNat := by
      cases away with
      | inl close => exact .inl (by omega)
      | inr far => exact .inr far
    rw [keep p outside, show initial.mem = _ from head.memory]
    apply cells_write8_outside
    intro collision
    rw [collision, address_delta] at away
    simp at away

def memoryWithLength (s : CPU) : Arm64.Memory :=
  reverseSeedLength (littleSeedLength s 8) (s.reg 28#5) 4

private theorem outsideLength (s : CPU) (p : Addr) (away : 16 ≤ (p - s.reg 28#5).toNat) :
    (memoryWithLength s).cells p = s.mem.cells p :=
  (reverseSeedLength_outside _ _ _ 4 (by decide) away).trans
    (littleSeedLength_outside s 8 (by decide) p away)

theorem seedPadding_memory (body : CPU) (seed : Vector UInt8 32) (base : Addr)
    (lengthAt : body.reg 28#5 = base + 112#64)
    (initial : ∀ i : Fin 128, body.mem.read8 (base + BitVec.ofNat 64 i.val) = zeroPaddedByte seed i.val)
    (i : Fin 128) :
    (memoryWithLength body).read8 (base + BitVec.ofNat 64 i.val) = (paddedSeed seed)[i.val].toBitVec := by
  by_cases before : i.val < 112
  · have away : 16 ≤ (base + BitVec.ofNat 64 i.val - body.reg 28#5).toNat := by
      have cancel (a b c : Addr) : a + b - (a + c) = b - c := by
        apply BitVec.sub_eq_iff_eq_add.mpr
        calc
          a + b = b + a := BitVec.add_comm _ _
          _ = (b - c + c) + a := by rw [BitVec.sub_add_cancel]
          _ = b - c + (a + c) := by ac_rfl
      rw [lengthAt, cancel, BitVec.sub_eq_add_neg]
      have offsets : ∀ j : Fin 112, 16 ≤ (BitVec.ofNat 64 j.val + (-112#64)).toNat := by decide +kernel
      exact offsets ⟨i.val, before⟩
    rw [read8_of_cell _ (outsideLength body _ away), initial i]
    simp [zeroPaddedByte, paddedSeed, show i.val ≠ 126 by omega]; split <;> (first | rfl | split <;> rfl)
  · let j : Fin 16 := ⟨i.val - 112, by have := i.isLt; omega⟩
    have address : base + BitVec.ofNat 64 i.val = body.reg 28#5 + BitVec.ofNat 64 j.val := by
      rw [lengthAt, BitVec.add_assoc, ← show BitVec.ofNat 64 112 = 112#64 from rfl,
        ← BitVec.ofNat_add, show 112 + j.val = i.val by dsimp [j]; omega]
    have encoded := seedLength_bigEndian body j
    rw [address, show (memoryWithLength body).read8 _ = _ from encoded]
    have same : j.val = 14 ↔ i.val = 126 := by dsimp [j]; omega
    simp [same, paddedSeed, show ¬i.val < 32 by omega, show i.val ≠ 32 by omega]
    split <;> rfl

end Crypto.SHA512Block.RISCV64
