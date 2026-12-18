import Proofs.BlsHashToG2Point.RISCVInstall
import Proofs.BlsHashToG2Point.RISCVClearSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

namespace Clear

open Crypto.BlsClearCofactor.RISCV64
open Crypto.BlsClearCofactor (Slot Buffers locations Site Callee)
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)
open Crypto.BlsClearCofactorImage
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.RISCV64 (MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (BorrowAgreement)
open Crypto.RISCV64.Linked (Loaded Replay Scheduled)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset)
open Crypto.BlsG2Mul.Standard.RISCV64 (Suffix)

structure Placement (l : Layout) (base : BitVec 64) (s : CPU) : Prop where
  bufferRAM : ∀ i, RAMWindow (l.slot i).base 288
  apart : ∀ p, (stack s).Contains p ∨ l.buffer p →
    ¬ (codeBytes s p ∨ (∃ k t, t.pc = target s.pc k ∧ cofactorStatic (target s.pc k) t p k))
  stackRAM : RAMWindow (stack s).base 2976
  program : Program (scopeAt s) s s
  baseEven : s.pc.toNat % 2 = 0
  padding : Suffix s.mem s.pc riscvInstructions #[0x13,0x00]
  tables : ∀ k (t : CPU), t.pc = target s.pc k →
    (∀ p, cofactorStatic (target s.pc k) t p k → t.mem.cells p = s.mem.cells p) →
    Tables (target s.pc k) t k
  pools : ∀ k (t : CPU), t.pc = target s.pc k →
    ∀ p, cofactorPools (target s.pc k) t p k → s.mem.canRead p 1 = true

variable {l : Layout} {base : BitVec 64} {s : CPU}

theorem clear (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .clear)
    (data : Phase.Input l s.mem .clear)
    : ClearCall.Setup l base s := by
  unfold Phase.Operands at op
  exact {
    room := h.room.narrow (by decide : 2976 ≤ 2976)
    src := op.1
    temp := op.2.1
    dst := op.2.2
    data := data
    bufferRead := h.bufferRead
    bufferWrite := h.bufferWrite
    stackWrite := fun p hit => h.stackWrite p (h.room.sub (by decide : 2976 ≤ 2976) hit)
    bufferRAM := p.bufferRAM
    apart := p.apart
    pc := h.pc
    aligned := h.aligned
    returnAligned := h.link
    stackRAM := p.stackRAM
    program := p.program
    baseEven := p.baseEven
    padding := p.padding
    tables := p.tables
    pools := p.pools
    readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 2976 ≤ 2976) hit)
  }

end Clear

#print axioms Clear.clear

end Crypto.BlsHashToG2Point.RISCV64.Stages
