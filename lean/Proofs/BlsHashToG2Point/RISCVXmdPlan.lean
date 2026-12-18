import Proofs.BlsHashToG2Point.RISCVCode
import Proofs.BlsHashToG2Point.XmdSpace
import Proofs.BlsXmd.RISCVInput

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5600000

namespace Crypto.BlsHashToG2Point.RISCV64

open Crypto.Baseline (Region)
open Crypto.BlsXmd.RISCV64 (Context Plan)
open Crypto.RISCV64 (callerImage)
open Crypto.RISCV64.SailPort

structure Grant (l : Layout) (c : Context) (top : BitVec 64)
    : Prop extends XmdGrants l c.sc top 112 480 (callerImage c.sha) where
  workRAM : RAMWindow (l.addr .xmd) (l.area .xmd).bytes
  codeRAM : RAMWindow c.sha Crypto.RISCV64.image.size
  stackRAM : RAMWindow (savedAt top 112-480) 480

variable {l : Layout} {c : Context} {top : BitVec 64}

def Grant.plan (g : Grant l c top) : Plan c where
  msg := l.msg
  dst := l.dst
  n := 256
  work := l.area .xmd
  uniform := l.area .buffer
  sp := savedAt top 112
  domain := g.valid.domain
  length := by decide
  window := {
    aligned := g.valid.aligned .xmd
    valid := g.valid.area .xmd
    available := g.toXmdSpace.available
    stack := g.toXmdSpace.alignment
    workRAM := g.workRAM
    codeRAM := g.codeRAM
    stackRAM := g.stackRAM

    workStack := g.toXmdSpace.area_stack .xmd
    workCode := g.toXmdGrants.work_code
    stackCode := g.toXmdGrants.stack_code
    textHeld := g.shared
    workHeld := g.work
    stackHeld := g.stack }
  workspaceFits := g.valid.xmd.1
  aligned := g.valid.aligned .buffer
  valid := g.valid.area .buffer
  capacity := by change 24 + 256 ≤ 280; decide
  outputHeld := g.buffer
  separate := g.valid.xmd.2.2
  outputStack := g.toXmdSpace.area_stack .buffer
  saves := g.toXmdSpace.saves
  saveWork := g.toXmdSpace.save_area .xmd
  saveOutput := g.toXmdSpace.save_area .buffer
  saveStack := g.toXmdSpace.apart_stack

def Grant.input (g : Grant l c top) {data : ByteArray} (x : Input l data)
    (grant : x.Grant c.sc top 592) : BlsXmd.RISCV64.Input g.plan data where
  region := x.region
  offset := x.offset
  size := x.size
  layout := x.layout
  accessible := x.extent
  valid := x.valid
  aligned := grant.aligned
  share := grant.shared
  work := g.toXmdSpace.input_area x .xmd
  uniform := g.toXmdSpace.input_area x .buffer
  saved := fun p hit => grant.stack p ⟨hit.1,g.toXmdSpace.high hit.2⟩
  hash := fun p hit => grant.stack p ⟨hit.1,g.toXmdSpace.low hit.2⟩

theorem Grant.sizes (g : Grant l c top) (m : Arm64.Memory) :
    ((l.initialized m).read64 g.plan.work.base).toNat = g.plan.work.bytes ∧
    ((l.initialized m).read64 g.plan.uniform.base).toNat = g.plan.uniform.bytes := by
  have room := g.valid.capacity
  have bound : l.work.base.toNat + l.work.bytes ≤ 2^64 := g.valid.work
  change ((l.initialized m).read64 (l.work.base+1704)).toNat = 696+l.msg.size+l.dst.size ∧
    ((l.initialized m).read64 (l.work.base+8)).toNat = 280
  rw [(initialized_read l m).2.2,(initialized_read l m).2.1,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,rfl⟩

#print axioms Grant.sizes

end Crypto.BlsHashToG2Point.RISCV64
