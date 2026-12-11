import Proofs.SHA512Update.ARM64Refill

namespace Crypto.SHA512Update.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub canRead_write8
  canWrite_write8 read8_write8 read8_of_cell cells_write8_outside byte128_address_inj address_delta)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay seedCopyByte)
open Crypto.SHA512OneShot.ARM64 (CopyView)

def unalignedCheck : List Arm64.Instr :=
  [.addSubImm .W64 .SUBS .xzr .x21 128#12 false, .bCond .CC (-64#64)]

def unalignedSetup : List Arm64.Instr :=
  [.addSubImm .W64 .ADD .x11 .x19 72#12 false, .moveWide .W64 .MOVZ .x10 128#16 0]

def unalignedByte : List Arm64.Instr :=
  seedCopyByte.take 2 ++ [.addSubImm .W64 .SUBS .x10 .x10 1#12 false, .bCond .NE (-12#64)]

theorem unaligned_checked :
    checkStraightLine program 240 unalignedCheck = true ∧
    checkStraightLine program 248 unalignedSetup = true ∧
    checkStraightLine program 256 unalignedByte = true := by decide +kernel

private theorem decrement_z (w : Word) :
    (Arm64.AddWithCarry64 w (~~~1#64) true).2.z = (w - 1#64 == 0#64) := by
  change ((Arm64.AddWithCarry64 w (~~~1#64) true).1 == 0#64) = _
  rw [addWithCarry64_sub]

structure UnalignedByteResult (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem.write8 (s.readReg64 .x11) (s.mem.read8 (s.readReg64 .x20))
  source : out.readReg64 .x20 = s.readReg64 .x20 + 1#64
  target : out.readReg64 .x11 = s.readReg64 .x11 + 1#64
  left : out.readReg64 .x10 = s.readReg64 .x10 - 1#64
  context : out.readReg64 .x19 = s.readReg64 .x19
  remaining : out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  status : out.status = s.status
  cursor : out.pc = s.pc + (if s.readReg64 .x10 = 1#64 then 16#64 else 0#64)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unaligned_byte_effect (s : Arm64.State)
    (read : s.mem.canRead (s.readReg64 .x20) 1 = true)
    (write : s.mem.canWrite (s.readReg64 .x11) 1 = true) :
    UnalignedByteResult s (runDecoded unalignedByte s) := by
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at read write
  have subtract := addWithCarry64_sub (s.regs.regs 10#5) 1#64
  change (Arm64.AddWithCarry64 (s.regs.regs 10#5) 18446744073709551614#64 true).1 = _ at subtract
  have z := decrement_z (s.regs.regs 10#5)
  change (Arm64.AddWithCarry64 (s.regs.regs 10#5) 18446744073709551614#64 true).2.z = _ at z
  have lastIff : s.regs.regs 10#5 - 1#64 = 0#64 ↔ s.regs.regs 10#5 = 1#64 := by bv_omega
  by_cases last : s.regs.regs 10#5 = 1#64 <;> constructor <;>
    simp (config := {decide := true}) [unalignedByte, seedCopyByte, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLdr, Arm64.execStr, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.setPState, Arm64.RegFile.read,
      Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      BitVec.truncate_eq_setWidth, BitVec.add_assoc, Arm64.ConditionHolds, read, write, subtract,
      z, beq_iff_eq, lastIff, last]

def unalignedPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => s
  | n + 1 => runDecoded unalignedByte (unalignedPrefix s n)

structure UnalignedCopyGrants (s : Arm64.State) : Prop where
  count : s.readReg64 .x10 = 128#64
  read : ∀ i : Fin 128, s.mem.canRead (s.readReg64 .x20 + BitVec.ofNat 64 i.val) 1 = true
  write : ∀ i : Fin 128, s.mem.canWrite (s.readReg64 .x11 + BitVec.ofNat 64 i.val) 1 = true
  separate : ∀ i : Fin 128, 128 ≤ (s.readReg64 .x20 + BitVec.ofNat 64 i.val - s.readReg64 .x11).toNat

structure UnalignedCopy (s out : Arm64.State) (n : Nat) : Prop where
  body : CopyView s (out.setPC s.pc) 128 n
  cursor : out.pc = s.pc + (if n = 128 then 16#64 else 0#64)
  remaining : out.readReg64 .x21 = s.readReg64 .x21

private theorem setPC_read {s : Arm64.State} (r : Arm64.Reg) : (s.setPC s.pc).readReg64 r = s.readReg64 r := by
  cases r <;> rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem unaligned_prefix_effect (s : Arm64.State) (g : UnalignedCopyGrants s) (n : Nat) (fit : n ≤ 128) :
    UnalignedCopy s (unalignedPrefix s n) n := by
  induction n with
  | zero =>
    refine ⟨⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, fun _ _ h => h, fun _ _ => rfl,
      fun j hj => False.elim (by omega), fun _ _ => rfl⟩, by simp [unalignedPrefix], rfl⟩
    · rw [unalignedPrefix, setPC_read, BitVec.add_zero]
    · rw [unalignedPrefix, setPC_read, BitVec.add_zero]
    · rw [unalignedPrefix, setPC_read, BitVec.sub_zero]
      exact g.count
  | succ n ih =>
    let mid := unalignedPrefix s n
    let i : Fin 128 := ⟨n, by omega⟩
    have prior := ih (by omega)
    have before := prior.body
    have src : mid.readReg64 .x20 = s.readReg64 .x20 + BitVec.ofNat 64 n := before.source
    have dst : mid.readReg64 .x11 = s.readReg64 .x11 + BitVec.ofNat 64 n := before.target
    have read : mid.mem.canRead (mid.readReg64 .x20) 1 = true := src ▸ before.read _ _ (g.read i)
    have write : mid.mem.canWrite (mid.readReg64 .x11) 1 = true := by
      rw [dst]
      exact (before.write _ _).trans (g.write i)
    have acted := unaligned_byte_effect mid read write
    have original : mid.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 n) =
        s.mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 n) := read8_of_cell _
      (before.outside _ (Nat.le_trans (by omega) (g.separate i)))
    have mem := acted.memory
    rw [src, dst, original] at mem
    have left : mid.readReg64 .x10 = 128#64 - BitVec.ofNat 64 n := before.left
    have last : mid.readReg64 .x10 = 1#64 ↔ n + 1 = 128 := by
      rw [left]
      have small : n < 128 := by omega
      have word : (BitVec.ofNat 64 n).toNat = n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      constructor
      · intro eq
        have idx := BitVec.sub_add_cancel 128#64 (BitVec.ofNat 64 n)
        rw [eq] at idx
        have num := congrArg BitVec.toNat idx
        simp only [BitVec.toNat_add, word, show (1#64).toNat = 1 from rfl,
          show (128#64).toNat = 128 from rfl, Nat.mod_eq_of_lt (by omega : 1 + n < 2 ^ 64)] at num
        omega
      · intro atEnd
        have : n = 127 := by omega
        rw [this]
        rfl
    change UnalignedCopy s (runDecoded unalignedByte mid) (n + 1)
    refine ⟨⟨rfl, ?_, ?_, ?_, acted.context.trans before.context, acted.stack.trans before.stack,
      acted.status.trans before.status, ?_, ?_, ?_, ?_⟩, ?_, acted.remaining.trans prior.remaining⟩
    · exact acted.source.trans (by rw [src, BitVec.ofNat_add, BitVec.add_assoc])
    · exact acted.target.trans (by rw [dst, BitVec.ofNat_add, BitVec.add_assoc])
    · exact acted.left.trans (by rw [left, BitVec.ofNat_add, ← BitVec.sub_sub])
    · intro p k grant
      change (runDecoded unalignedByte mid).mem.canRead p k = true
      rw [mem]
      exact canRead_write8 _ _ _ _ _ (before.read p k grant)
    · intro p k
      change (runDecoded unalignedByte mid).mem.canWrite p k = _
      rw [mem, canWrite_write8]
      exact before.write _ _
    · intro j hj
      change (runDecoded unalignedByte mid).mem.read8 _ = _
      rw [mem, read8_write8]
      by_cases final : j = n
      · rw [final, if_pos rfl]
      · have different : s.readReg64 .x11 + BitVec.ofNat 64 j ≠ s.readReg64 .x11 + BitVec.ofNat 64 n :=
          fun same => final ((byte128_address_inj _ ⟨j, by omega⟩ ⟨n, by omega⟩).mp same)
        rw [if_neg different]
        exact before.contents j (by omega)
    · intro p away
      change (runDecoded unalignedByte mid).mem.cells p = _
      rw [mem]
      have apart : p ≠ s.readReg64 .x11 + BitVec.ofNat 64 n := by
        intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at away
        omega
      exact (cells_write8_outside _ _ _ _ apart).trans (before.outside p (by omega))
    · have midPC : mid.pc = s.pc := by
        have exactPC := prior.cursor
        simpa only [if_neg (by omega : n ≠ 128), BitVec.add_zero] using exactPC
      simp only [acted.cursor, last, midPC]

end Crypto.SHA512Update.ARM64
