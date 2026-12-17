import Proofs.KzgG1Fft.ARMSelect

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {s t : State} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

/-- Caller registers surviving the call instruction and the complete child return.
    The first machine state is the state immediately before the call instruction. -/
structure Returned (base : Address) (op : Site) (s t : State) : Prop where
  live : t.status = .Running
  pc : t.pc = link base op
  stack : t.sp = s.sp
  vals : t.readReg64 .x19 = s.readReg64 .x19
  count : t.readReg64 .x20 = s.readReg64 .x20
  roots : t.readReg64 .x21 = s.readReg64 .x21
  depth : t.readReg64 .x23 = s.readReg64 .x23
  stride : t.readReg64 .x24 = s.readReg64 .x24
  index : t.readReg64 .x25 = s.readReg64 .x25
  frame : t.readReg64 .x22 = s.readReg64 .x22
  low : t.readReg64 .x26 = s.readReg64 .x26
  high : t.readReg64 .x27 = s.readReg64 .x27

variable {op : Site} {u : State}

theorem resume_mark (h : Mark r f base s (.args op c))
    (pre : Prepared op s u) (ret : Returned base op u t) :
    Mark r f base t (afterCall c op) := by
  have g := h.regs
  have a : Selected r f s c op := h.data
  have p := a.pair
  obtain ⟨_,_,_,_,_,sp,_,high,vals,count,roots,space,depth,stride,idx,low⟩ := pre
  have kept : Registers r f t :=
    ⟨ret.live,ret.stack.trans (sp.trans g.stack),ret.vals.trans (vals.trans g.vals),
      ret.count.trans (count.trans g.count),ret.roots.trans (roots.trans g.roots),
      ret.frame.trans (space.trans g.space)⟩
  have pair : PairRegs t c.d c.m c.j :=
    ⟨⟨ret.depth.trans (depth.trans p.depth),ret.stride.trans (stride.trans p.stride)⟩,
      ret.index.trans (idx.trans p.index)⟩
  have ptr : Pointers r f t c (op == .canonical) := by
    have a0 := a.ptr.low
    have a1 := a.ptr.high
    constructor
    · rw [ret.low,low,a0,g.vals]
      cases op <;> simp [point_address,loSlot]
    · rw [ret.high,high,a1,g.vals]
      cases op <;> simp [point_address,hiSlot]

  refine ⟨kept,ret.pc.trans (after_address base op c),?_⟩
  cases op <;> simp only [afterCall,track]
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr⟩

#print axioms resume_mark

end Crypto.Kzg.G1Fft.ARM64
