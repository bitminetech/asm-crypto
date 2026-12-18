import Proofs.BlsHashToG2Point.ARMInstall
import Proofs.BlsHashToG2Point.ARMClearSetup

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

namespace Clear

open Crypto.BlsClearCofactor.ARM64
open Crypto.BlsClearCofactor (Slot Buffers locations Site Callee)
open Arm64 (Instr State Reg)
open Crypto.BlsClearCofactorImage
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG2Double (pointRegion readPoint decode)
open Crypto.BlsG2Mul (Holds Canonical)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)

structure Placement (l : Layout) (base : BitVec 64) (s : Arm64.State) : Prop where
  apart : ∀ p, (stack s).Contains p ∨ l.buffer p →
    ¬ ((∃ i, (imageRegion base i).Contains p) ∨ constants base p)
  alignedBase : base.toNat % 8 = 0
  code : ∀ i, (imageAt base i).CodeLoaded s.mem
  codeValid : ∀ i, (imageRegion base i).Valid
  tables : LinkedTables base s.mem
  pools : ∀ p, constants base p → s.mem.canRead p 1 = true

variable {l : Layout} {base : BitVec 64} {s : Arm64.State}

theorem clear (h : Entry l base s) (p : Placement l base s)
    (op : Phase.Operands l (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2) .clear)
    (data : Phase.Input l s.mem .clear)
    : ClearCall.Setup l base s := by
  unfold Phase.Operands at op
  exact {
    room := h.room.narrow (by decide : 2912 ≤ 2912)
    src := op.1
    temp := op.2.1
    dst := op.2.2
    data := data
    bufferRead := h.bufferRead
    bufferWrite := h.bufferWrite
    stackWrite := fun p hit => h.stackWrite p (h.room.sub (by decide : 2912 ≤ 2912) hit)
    apart := p.apart
    pc := h.pc
    live := h.live
    aligned := h.aligned
    alignedBase := p.alignedBase
    alignedReturn := h.link
    code := p.code
    codeValid := p.codeValid
    tables := p.tables
    pools := p.pools
    readStack := fun p hit => h.stackRead p (h.room.sub (by decide : 2912 ≤ 2912) hit)
  }

end Clear

#print axioms Clear.clear

end Crypto.BlsHashToG2Point.ARM64.Stages
