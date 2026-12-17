import Proofs.KzgG1Fft.RISCVSelect
import Proofs.KzgG1Fft.RISCVCopyTrace
import Proofs.KzgG1Fft.Transfer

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

structure AtWord (r : Request) (f : Stack) (base : Address) (s : CPU) (c : Cursor) (i : Nat) : Prop where
  regs : Registers r f s
  pair : PairRegs s c.d c.m c.j
  pc : s.pc = base + (if i < 18 then 158#64 else 174#64)
  src : s.reg 5#5 = wordAt (buffer f).base i
  dst : s.reg 24#5 = wordAt (loSlot r c).base i
  stop : s.reg 6#5 = (buffer f).base + 144#64

variable {i : Nat}
theorem CopyKept.kept (h : CopyKept s t) (g : Registers r f s) (p : PairRegs s d m j) :
    Registers r f t ∧ PairRegs t d m j := by
  obtain ⟨sp,_,vals,count,roots,_,depth,stride,idx,_⟩ := h
  exact ⟨⟨trivial,sp.trans g.stack,vals.trans g.vals,count.trans g.count,
    roots.trans g.roots,g.space⟩,
    ⟨⟨depth.trans p.depth,stride.trans p.stride⟩,idx.trans p.index⟩⟩

theorem copy_begin (h : Mark r f base s (.copy c)) :
    AtWord r f base (execute copyStart s) c 0 ∧ (execute copyStart s).mem = s.mem := by
  have d : PairRegs s c.d c.m c.j ∧ Pointers r f s c false := h.data
  obtain ⟨k,mem,pc,src,stop,dst⟩ := copy_start s
  obtain ⟨g,p⟩ := k.kept h.regs d.1
  refine ⟨⟨g,p,?_, ?_,?_,?_⟩,mem⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · simp [src,h.regs.stack,buffer,localSlot,g.space,wordAt]
  · simp [dst,d.2.low,wordAt]
  · rw [stop,h.regs.stack,buffer,localSlot,g.space,BitVec.add_assoc]
    rfl

theorem AtWord.position (h : AtWord r f base s c i) (hi : i < 18) : s.pc = base + 158#64 := by
  rw [h.pc,if_pos hi]

theorem AtWord.finish (h : AtWord r f base s c 18) : Mark r f base s (.latch c) :=
  ⟨h.regs,h.pc,h.pair⟩

theorem AtWord.next (h : AtWord r f base s c i) (hi : i < 18) (fit : (buffer f).base.toNat + 144 < 2^64) :
    AtWord r f base (execute copy s) c (i+1) ∧
    view (execute copy s) = transferWord (buffer f) (loSlot r c) (view s) i := by
  obtain ⟨k,mem,src,stop,dst,pc⟩ := copy_effect s
  obtain ⟨g,p⟩ := k.kept h.regs h.pair
  refine ⟨⟨g,p,?_,?_,?_,stop.trans h.stop⟩,?_⟩
  · rw [pc,h.position hi,h.src,h.stop]
    simp only [pointer_branch _ fit i hi]
    split
    · rfl
    · rw [BitVec.add_assoc]
      rfl
  · rw [src,h.src,wordAt_next]
  · rw [dst,h.dst,wordAt_next]
  · rw [view,mem,h.src,h.dst];rfl

#print axioms AtWord.next

end Crypto.Kzg.G1Fft.RISCV64
