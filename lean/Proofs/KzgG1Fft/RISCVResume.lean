import Proofs.KzgG1Fft.RISCVSelect

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.G1Fft.RISCV64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)
open Cursor (word)
open Crypto.RISCV64 (CPU Access)
open Crypto.X25519.Invert.RISCV64 (execute observations)

variable {s t : CPU} {r : Request} {f : Stack} {base : Address} {c : Cursor} {d m j : Nat}

/-- Caller registers surviving the call instruction and the complete child return.
    The first machine state is the state immediately before the call instruction. -/
structure Returned (base : Address) (op : Site) (s t : CPU) : Prop where
  live : True
  pc : t.pc = link base op
  stack : t.reg 2#5 = s.reg 2#5
  vals : t.reg 9#5 = s.reg 9#5
  count : t.reg 18#5 = s.reg 18#5
  roots : t.reg 19#5 = s.reg 19#5
  depth : t.reg 21#5 = s.reg 21#5
  stride : t.reg 22#5 = s.reg 22#5
  index : t.reg 23#5 = s.reg 23#5
  low : t.reg 24#5 = s.reg 24#5
  high : t.reg 25#5 = s.reg 25#5

variable {op : Site} {u : CPU}

theorem resume_mark (h : Mark r f base s (.args op c))
    (pre : Prepared op s u) (ret : Returned base op u t) :
    Mark r f base t (afterCall c op) := by
  have g := h.regs
  have a : Selected r f s c op := h.data
  have p := a.pair
  obtain ⟨_,_,_,_,sp,_,high,vals,count,roots,_,depth,stride,idx,low⟩ := pre
  have kept : Registers r f t :=
    ⟨ret.live,ret.stack.trans (sp.trans g.stack),ret.vals.trans (vals.trans g.vals),
      ret.count.trans (count.trans g.count),ret.roots.trans (roots.trans g.roots),
      g.space⟩
  have pair : PairRegs t c.d c.m c.j :=
    ⟨⟨ret.depth.trans (depth.trans p.depth),ret.stride.trans (stride.trans p.stride)⟩,
      ret.index.trans (idx.trans p.index)⟩
  have ptr : Pointers r f t c (op == .canonical) := by
    exact ⟨ret.low.trans (low.trans a.ptr.low),ret.high.trans (high.trans a.ptr.high)⟩

  refine ⟨kept,ret.pc.trans (after_address base op c),?_⟩
  cases op <;> simp only [afterCall,track]
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr,by simp⟩
  · exact ⟨pair,ptr⟩

#print axioms resume_mark

end Crypto.Kzg.G1Fft.RISCV64
