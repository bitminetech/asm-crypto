import Proofs.KzgG1Fft.X86Select
import Proofs.KzgG1Fft.X86CopyTrace
import Proofs.KzgG1Fft.Transfer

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

structure AtWord (r : Request) (f : Stack) (base : Address) (s : Cpu) (c : Cursor) (i : Nat) : Prop where
  regs : Registers r f s
  pair : PairRegs s c.d c.m c.j
  pc : s.rip = base + (if i < 18 then 227#64 else 252#64)
  dst : s.regs.get .rdx = (loSlot r c).base
  count : s.regs.get .rcx = word (8 * i)

variable {i : Nat}
theorem CopyKept.kept (h : CopyKept s t) (g : Registers r f s) (p : PairRegs s d m j) :
    Registers r f t ∧ PairRegs t d m j := by
  obtain ⟨l,sp,vals,count,roots,idx,depth,stride⟩ := h
  exact ⟨⟨l,sp.trans g.stack,vals.trans g.vals,count.trans g.count,
    roots.trans g.roots,g.space⟩,
    ⟨⟨depth.trans p.depth,stride.trans p.stride⟩,idx.trans p.index⟩⟩

theorem copy_begin (h : Mark r f base s (.copy c)) :
    AtWord r f base (execute copyStart s) c 0 ∧ (execute copyStart s).mem = s.mem := by
  have d : PairRegs s c.d c.m c.j ∧ Pointers r f s c false := h.data
  obtain ⟨k,mem,pc,dst,count⟩ := copy_start s h.regs.live
  obtain ⟨g,p⟩ := k.kept h.regs d.1
  refine ⟨⟨g,p,?_, ?_,count⟩,mem⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [dst,h.regs.stack,d.2.low]

theorem AtWord.position (h : AtWord r f base s c i) (hi : i < 18) : s.rip = base + 227#64 := by
  rw [h.pc,if_pos hi]

theorem AtWord.finish (h : AtWord r f base s c 18) : Mark r f base s (.latch c) :=
  ⟨h.regs,h.pc,h.pair⟩

open Crypto.X86_64 (byteView_read64 byteView_write64)

theorem AtWord.source (h : AtWord r f base s c i) :
    s.regs.get .rsp + s.regs.get .rcx + 160#64 = wordAt (buffer f).base i := by
  rw [h.regs.stack,h.count,BitVec.add_assoc,BitVec.add_comm _ 160#64,← BitVec.add_assoc,
    wordAt,buffer,localSlot,h.regs.space]

theorem AtWord.target (h : AtWord r f base s c i) :
    s.regs.get .rdx + s.regs.get .rcx = wordAt (loSlot r c).base i := by rw [h.dst,h.count];rfl

theorem AtWord.next (h : AtWord r f base s c i) (hi : i < 18) (target : canonical s.rip = true) :
    AtWord r f base (execute copy s) c (i+1) ∧
    view (execute copy s) = transferWord (buffer f) (loSlot r c) (view s) i := by
  obtain ⟨k,mem,dst,count,pc⟩ := copy_effect s h.regs.live target
  obtain ⟨g,p⟩ := k.kept h.regs h.pair
  refine ⟨⟨g,p,?_,dst.trans h.dst,?_⟩,?_⟩
  · rw [pc,h.position hi,h.count]
    simp only [word,wordAt_branch i hi]
    split
    · rfl
    · rw [BitVec.add_assoc]
      rfl
  · rw [count,h.count,Nat.mul_succ,word,word,BitVec.ofNat_add]
  · rw [view,mem,byteView_write64,byteView_read64,← BitVec.add_assoc,h.source,h.target];rfl

#print axioms AtWord.next

end Crypto.Kzg.G1Fft.X86_64
