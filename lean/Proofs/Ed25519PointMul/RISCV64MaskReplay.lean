import Proofs.Ed25519PointMul.RISCV64Special
import Proofs.Ed25519PointMul.RISCV64Mask
import Proofs.Ed25519PointMul.RISCV64Latch
import Proofs.Ed25519PublicKey.RISCV64PublicSegments

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Reg Width)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp CallerText BorrowedSailTrace observePolyCode
  forwardEven observePoly_eq)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_read)
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

def maskPrefix : List Op :=
  [Crypto.Poly1305.RISCV64.scalar (.srli 5 18 3#6) 4, Crypto.Poly1305.RISCV64.scalar (.add 5 5 9) 2,
   Crypto.Poly1305.RISCV64.scalar (.load .byte 5 5 0) 4, Crypto.Poly1305.RISCV64.scalar (.andi 6 18 7#64) 4]

def maskTail : List Op :=
  [Crypto.Poly1305.RISCV64.scalar (.andi 5 5 1#64) 4, Crypto.Poly1305.RISCV64.scalar (.addi 5 5 (-1#64)) 2,
   Crypto.Poly1305.RISCV64.scalar (.add 7 0 2) 2, Crypto.Poly1305.RISCV64.scalar (.addi 13 2 128#64) 2]

def maskedMid (s : CPU) := (NativeOp.core (.shiftRight 5 5 6)).step (execute maskPrefix s)

def scalarAddress (s : CPU) : Addr := (s.reg 18#5 >>> 3) + s.reg 9#5

private theorem maskPrefixData (s : CPU) : dataEvents maskPrefix s = [Access.read (scalarAddress s) .byte] := by
  simp (config := {decide := true}) [maskPrefix, scalarAddress, dataEvents, Crypto.Poly1305.RISCV64.scalar,
    Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg]

def maskEvents (s : CPU) : List (List Access) :=
  observePolyCode maskPrefix s ++ ([[.fetch (s.pc + 14#64) 4]] ++ observePolyCode maskTail (maskedMid s))

private theorem scalarByteIndex (i : Fin 256) :
    (BitVec.ofNat 64 i.val >>> 3) = BitVec.ofNat 64 (i.val / 8) :=
  (show ∀ j : Fin 256, (BitVec.ofNat 64 j.val >>> 3) = BitVec.ofNat 64 (j.val / 8) by decide +kernel) i

private theorem scalarBitIndex (i : Fin 256) :
    ((BitVec.ofNat 64 i.val &&& 7#64).toNat % 64) = i.val % 8 :=
  (show ∀ j : Fin 256, ((BitVec.ofNat 64 j.val &&& 7#64).toNat % 64) = j.val % 8 by decide +kernel) i

theorem scalarBit_eq (s : CPU) (i : Fin 256) (idx : s.reg 18#5 = BitVec.ofNat 64 i.val) :
    scalarBit s = ScalarBit (scalarAt s (s.reg 9#5)) i.val := by
  rw [scalarBit, maskBits, idx, scalarByteIndex, scalarBitIndex, scalarBit_byte]
  simp only [scalarAt, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  rw [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.add_comm]
  have small : i.val % 8 < 64 := (Nat.mod_lt _ (by decide : 0 < 8)).trans (by decide)
  simp [small]

private theorem maskPrefixPC (s : CPU) : (execute maskPrefix s).pc = s.pc + 14#64 := by
  simp (config := {decide := true}) [maskPrefix, execute, Crypto.Poly1305.RISCV64.scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, BitVec.add_assoc]

theorem maskReplay {base : Addr} (c : Call base) {s : CPU} {past : List (List Access)}
    (run : Trace base c.cpu c.start past s) (pc : s.pc = base + 190#64) (i : Fin 256)
    (idx : s.reg 18#5 = BitVec.ofNat 64 i.val) (ptr : s.reg 9#5 = (scalarRegion c.cpu).base) :
    Trace base c.cpu s (maskEvents s) (maskRun s) := by
  have evenBase : base.toNat % 2 = 0 := by have := c.aligned; omega
  have even (offset : Nat) (ok : offset % 2 = 0) (u : CPU)
      (atPC : u.pc = base + BitVec.ofNat 64 offset) : u.pc.toNat % 2 = 0 :=
    atPC ▸ forwardEven _ _ evenBase ok
  have data (a : Access) (h : a ∈ dataEvents maskPrefix s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [maskPrefixData, List.mem_singleton] at h
    subst a
    have address : scalarAddress s = (scalarRegion c.cpu).base + BitVec.ofNat 64 (i.val / 8) := by
      rw [scalarAddress, idx, ptr, scalarByteIndex, BitVec.add_comm]
    rw [address]
    have small : i.val / 8 < 32 := by have := i.isLt; omega
    have held := caller_region_contains_offset (scalarRegion c.cpu) c.scalarRAM.noWrap (i.val / 8) small
    have read := run.keepsRead _ _ ((restricted_read (oneByte (P := (borrow base c.cpu).protected)
      (.inl (.inr (.inr (.inl held)))))).trans (c.scalarRead _ held))
    refine ⟨?_, ?_⟩
    · change ((_ % 1 == 0) && s.mem.canRead _ 1) = true
      rw [read, Nat.mod_one]
      rfl
    · change RAMWindow ((scalarRegion c.cpu).base + BitVec.ofNat 64 (i.val / 8)) 1
      exact c.scalarRAM.offset (by omega) (by decide)
  have first := segment (scope := borrow base c.cpu) (start := 76) (count := 4) maskPrefix
    (c.wrapper.native run) (show s.pc = base + 190#64 from pc) (even 190 (by decide) s pc)
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (c.permissions.preserved run.permissions) data
  have shiftPC : (execute maskPrefix s).pc = base + 204#64 := by rw [maskPrefixPC, pc, BitVec.add_assoc]; rfl
  have through := run.append first
  have shift := special shiftSite (by unfold ChunkPacked; decide +kernel) (by decide) (c.wrapper.native through) shiftPC
    (even 204 (by decide) _ shiftPC) (c.permissions.preserved through.permissions) rfl (by decide +kernel)
  rw [maskPrefixPC] at shift
  have stage := through.append shift
  have tailPC : (maskedMid s).pc = base + 208#64 := by
    change (execute maskPrefix s).pc + 4#64 = _
    rw [shiftPC, BitVec.add_assoc]
    rfl
  have final := segment (scope := borrow base c.cpu) (start := 81) (count := 4) maskTail
    (c.wrapper.native stage) tailPC (even 208 (by decide) _ tailPC)
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (c.permissions.preserved stage.permissions) (fun _ impossible => False.elim (List.not_mem_nil impossible))
  exact first.append (shift.append final)

def decrementCode : List Op := [Crypto.Poly1305.RISCV64.scalar (.addi 18 18 (-1#64)) 2]

def decremented (s : CPU) := execute decrementCode s

def latchEvents (s : CPU) : List (List Access) := [[.fetch s.pc 2], [.fetch (s.pc + 2#64) 4]]

theorem latchReplay {base : Addr} (c : Call base) {s : CPU} {past : List (List Access)}
    (run : Trace base c.cpu c.start past s) (pc : s.pc = base + 248#64) :
    Trace base c.cpu s (latchEvents s) (afterScalarLatch s) := by
  have evenBase : base.toNat % 2 = 0 := by have := c.aligned; omega
  have first := segment (scope := borrow base c.cpu) (start := 93) (count := 1) decrementCode
    (c.wrapper.native run) pc (pc.symm ▸ forwardEven _ _ evenBase (by decide))
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (c.permissions.preserved run.permissions) (fun _ impossible => False.elim (List.not_mem_nil impossible))
  have midPC : (decremented s).pc = base + 250#64 := by
    change s.pc + 2#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have through := run.append first
  have second := special latchSite (by unfold ChunkPacked; decide +kernel) (by decide) (c.wrapper.native through) midPC
    (midPC.symm ▸ forwardEven _ _ evenBase (by decide)) (c.permissions.preserved through.permissions) rfl (by decide +kernel)
  exact first.append second

end Crypto.Ed25519.PointMul.RISCV64
