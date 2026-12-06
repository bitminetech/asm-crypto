import Proofs.SHA512OneShot.RISCV64UpdateBlocks
import Proofs.SHA512OneShot.RISCV64TailCopy

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.Reference.SHA512Block (Block compress)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.SHA512Block.RISCV64

def copySetup (s : CPU) (n : Nat) := execute seedUpdateCopySetup (runUpdateBlocks n s)
def copyEnd (s : CPU) (n tail : Nat) := seedCopyGuard.step (runSeedCopy (copySetup s n) tail)

private theorem hashBeforeBuffer (base : Addr) (i j : Fin 8) :
    128 ≤ (base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + 72#64)).toNat := by
  have canceled : base + wordOffset i.val + BitVec.ofNat 64 j.val - (base + 72#64) =
      wordOffset i.val + BitVec.ofNat 64 j.val - 72#64 := by
    rw [BitVec.add_assoc, ← BitVec.sub_sub,
      BitVec.add_comm base (wordOffset i.val + BitVec.ofNat 64 j.val), BitVec.add_sub_cancel]
  rw [canceled]
  exact (show ∀ i j : Fin 8, 128 ≤ (wordOffset i.val + BitVec.ofNat 64 j.val - 72#64).toNat by
    decide +kernel) i j

structure UpdateData (s out : CPU) (blocks tail : Nat) : Prop where
  cursor : out.pc = s.pc + 48#64
  context : out.reg 8#5 = s.reg 8#5
  stack : out.reg 2#5 = s.reg 2#5
  frame : ∀ p : Addr,
    (blocks ≠ 0 → outsideFrame (fullCall s) p) → 64 ≤ (p - s.reg 8#5).toNat →
    tail ≤ (p - (s.reg 8#5 + 72#64)).toNat → out.mem.cells p = s.mem.cells p
  digest : ∀ i : Fin 8, out.mem.read64 (s.reg 8#5 + wordOffset i.val) =
    (runUpdateBlocks blocks s).mem.read64 (s.reg 8#5 + wordOffset i.val)
  contents : ∀ i < tail,
    out.mem.read8 (s.reg 8#5 + 72#64 + BitVec.ofNat 64 i) =
      (runUpdateBlocks blocks s).mem.read8 (s.reg 9#5 + BitVec.ofNat 64 (128 * blocks + i))

set_option maxRecDepth 8192 in
theorem updateData_effect (s : CPU) (blocks : List Block)
    (count : s.reg 18#5 >>> 7 = BitVec.ofNat 64 blocks.length)
    (ready : blocks ≠ [] → CompressorInput (fullCall s) blocks)
    (apart : ∀ i < (s.reg 18#5).toNat % 128,
      (s.reg 18#5).toNat % 128 ≤
        (s.reg 9#5 + BitVec.ofNat 64 (128 * blocks.length + i) - (s.reg 8#5 + 72#64)).toNat) :
    UpdateData s (copyEnd s blocks.length ((s.reg 18#5).toNat % 128)) blocks.length
      ((s.reg 18#5).toNat % 128) := by
  let tail := (s.reg 18#5).toNat % 128
  let before := runUpdateBlocks blocks.length s
  let start := copySetup s blocks.length
  let copied := runSeedCopy start tail
  have blocksDone := runUpdateBlocks_control s blocks count ready
  have args := tailCopySetup_effect before
  have src : start.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 (128 * blocks.length) :=
    args.source.trans blocksDone.stream
  have dst : start.reg 7#5 = s.reg 8#5 + 72#64 := args.destination.trans (congrArg (· + 72#64) blocksDone.context)
  have bytes : start.reg 6#5 = BitVec.ofNat 64 tail := by
    apply BitVec.eq_of_toNat_eq
    have fit : tail < 2^64 := (Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide)
    rw [show start.reg 6#5 = _ from args.bytes, show before.reg 18#5 = _ from blocksDone.length,
      tailCount, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit]
  have disjoint : ∀ i < tail, tail ≤ (start.reg 9#5 + BitVec.ofNat 64 i - start.reg 7#5).toNat := by
    intro i fit
    rw [src, dst, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact apart i fit
  have run := runTailCopy_result start tail (Nat.le_of_lt (Nat.mod_lt _ (by decide))) bytes disjoint tail (by omega)
  have finish : copied.reg 6#5 = 0#64 := by
    rw [show copied.reg 6#5 = _ from run.count, Nat.sub_self]
  have exit : copyEnd s blocks.length tail = copied.advance 20 := seedCopyGuard_out copied finish
  have ctx : start.reg 8#5 = before.reg 8#5 := by
    change (execute seedUpdateCopySetup before).reg 8#5 = _
    simp (config := {decide := true}) [seedUpdateCopySetup, execute, scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.put, CPU.advance, CPU.reg]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exit, Crypto.RISCV64.pc_advance, show copied.pc = _ from run.pc,
      show start.pc = _ from args.cursor, show before.pc = _ from blocksDone.resume, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [exit, Crypto.RISCV64.reg_advance, run.regs _ (by decide) (by decide) (by decide) (by decide), ctx,
      show before.reg 8#5 = _ from blocksDone.context]
  · rw [exit, Crypto.RISCV64.reg_advance, run.regs _ (by decide) (by decide) (by decide) (by decide),
      show start.reg 2#5 = _ from args.stack, show before.reg 2#5 = _ from blocksDone.stack]
  · intro p safe digest buffer
    have kept := run.outside p (by rw [dst]; exact buffer)
    have preserved := runUpdateBlocks_outside s blocks ready p
      (fun nonempty => safe (fun zero => nonempty (List.length_eq_zero_iff.mp zero))) digest
    rw [exit]
    change copied.mem.cells p = s.mem.cells p
    rw [kept, show start.mem = before.mem from args.memory]
    exact preserved
  · intro i
    rw [exit]
    change copied.mem.read64 _ = before.mem.read64 _
    rw [← show start.mem = before.mem from args.memory]
    apply read64_eq_of_cells
    intro j
    apply run.outside
    rw [dst]
    exact (Nat.le_of_lt (Nat.mod_lt _ (by decide))).trans (hashBeforeBuffer _ i j)
  · intro i inside
    have copiedByte := run.copied i inside
    change copied.mem.read8 _ = _ at copiedByte
    have address : s.reg 9#5 + BitVec.ofNat 64 (128 * blocks.length) + BitVec.ofNat 64 i =
        s.reg 9#5 + BitVec.ofNat 64 (128 * blocks.length + i) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    rw [src, dst, address, show start.mem = before.mem from args.memory] at copiedByte
    rw [exit]
    exact copiedByte

end Crypto.SHA512OneShot.RISCV64
