import Proofs.KzgG1Fft.X86Select

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.X86_64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)

variable {s t : Cpu} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

/-- Caller registers surviving the call instruction and the complete child return.
    The first machine state is the state immediately before the call instruction. -/
structure Returned (base : Address) (op : Site) (s t : Cpu) : Prop where
  live : t.ms = none
  pc : t.rip = link base op
  stack : t.regs.get .rsp = s.regs.get .rsp
  vals : t.regs.get .rbx = s.regs.get .rbx
  count : t.regs.get .rbp = s.regs.get .rbp
  roots : t.regs.get .r12 = s.regs.get .r12
  depth : t.regs.get .r14 = s.regs.get .r14
  stride : t.regs.get .r15 = s.regs.get .r15
  index : t.regs.get .r13 = s.regs.get .r13

variable {op : Site} {u : Cpu}

theorem resume_mark (h : Mark r f base s (.args op c))
    (pre : Prepared op s u) (ret : Returned base op u t)
    (l : Layout r f) (hc : c.Valid r.k)
    (effect : Frame f (op.dest r f c) (view s) (view t)) :
    Mark r f base t (afterCall c op) := by
  have g := h.regs
  have a : Selected r f s c op := h.data
  have p := a.pair
  obtain ⟨_,_,_,_,sp,_,_,vals,count,roots,idx,depth,stride⟩ := pre
  have kept : Registers r f t :=
    ⟨ret.live,ret.stack.trans (sp.trans g.stack),ret.vals.trans (vals.trans g.vals),
      ret.count.trans (count.trans g.count),ret.roots.trans (roots.trans g.roots),
      g.space⟩
  have pair : PairRegs t c.d c.m c.j :=
    ⟨⟨ret.depth.trans (depth.trans p.depth),ret.stride.trans (stride.trans p.stride)⟩,
      ret.index.trans (idx.trans p.index)⟩
  have ptr : Pointers r f t c (op == .canonical) := by
    have a0 := (cell l g.space (i := 0) (by decide)).kept l hc op effect
    have a1 := (cell l g.space (i := 8) (by decide)).kept l hc op effect
    simp only [savedPtr,word,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] at a0 a1
    exact ⟨a0.trans a.ptr.low,a1.trans a.ptr.high⟩

  refine ⟨kept,ret.pc.trans (after_address base op c),?_⟩
  cases op <;> simp only [afterCall,track]
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr⟩

#print axioms resume_mark

end Crypto.Kzg.G1Fft.X86_64
