import Proofs.KzgG1Fft.ARMSelect
import Proofs.KzgG1Fft.ARMCopyTrace
import Proofs.KzgG1Fft.Transfer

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

structure AtWord (r : Request) (f : Stack) (base : Address) (s : State) (c : Cursor) (i : Nat) : Prop where
  regs : Registers r f s
  pair : PairRegs s c.d c.m c.j
  pc : s.pc = base + (if i < 18 then 188#64 else 208#64)
  src : s.readReg64 .x9 = (buffer f).base
  dst : s.readReg64 .x26 = (loSlot r c).base
  count : s.readReg64 .x10 = word (8 * i)

variable {i : Nat}
theorem CopyKept.kept (h : CopyKept s t) (g : Registers r f s) (p : PairRegs s d m j) :
    Registers r f t ∧ PairRegs t d m j ∧ t.readReg64 .x26 = s.readReg64 .x26 := by
  obtain ⟨l,sp,vals,count,roots,stk,depth,stride,idx,ptr,_⟩ := h
  exact ⟨⟨l.trans g.live,sp.trans g.stack,vals.trans g.vals,count.trans g.count,
    roots.trans g.roots,stk.trans g.space⟩,
    ⟨⟨depth.trans p.depth,stride.trans p.stride⟩,idx.trans p.index⟩,ptr⟩

theorem copy_begin (h : Mark r f base s (.copy c)) (space : bias f = 0) :
    AtWord r f base (runDecoded copyStart s) c 0 ∧ (runDecoded copyStart s).mem = s.mem := by
  have d : PairRegs s c.d c.m c.j ∧ Pointers r f s c false := h.data
  obtain ⟨k,mem,pc,src,count⟩ := copy_start s
  obtain ⟨g,p,dest⟩ := k.kept h.regs d.1
  refine ⟨⟨g,p,?_, ?_,dest.trans d.2.low,count⟩,mem⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [src,h.regs.space,buffer,localSlot,space]

theorem AtWord.position (h : AtWord r f base s c i) (hi : i < 18) : s.pc = base + 188#64 := by
  rw [h.pc,if_pos hi]

theorem AtWord.finish (h : AtWord r f base s c 18) : Mark r f base s (.latch c) :=
  ⟨h.regs,h.pc,h.pair⟩

theorem AtWord.source (h : AtWord r f base s c i) :
    s.readReg64 .x9 + s.readReg64 .x10 = wordAt (buffer f).base i := by rw [h.src,h.count];rfl
theorem AtWord.target (h : AtWord r f base s c i) :
    s.readReg64 .x26 + s.readReg64 .x10 = wordAt (loSlot r c).base i := by rw [h.dst,h.count];rfl

theorem AtWord.next (h : AtWord r f base s c i) (hi : i < 18)
    (read : s.mem.canRead (wordAt (buffer f).base i) 8 = true)
    (write : s.mem.canWrite (wordAt (loSlot r c).base i) 8 = true) :
    AtWord r f base (runDecoded copy s) c (i+1) ∧
    view (runDecoded copy s) = transferWord (buffer f) (loSlot r c) (view s) i := by
  obtain ⟨k,mem,src,count,pc⟩ := copy_effect s (by rw [h.source];exact read) (by rw [h.target];exact write)
  obtain ⟨g,p,dest⟩ := k.kept h.regs h.pair
  refine ⟨⟨g,p,?_,src.trans h.src,dest.trans h.dst,?_⟩,?_⟩
  · rw [pc,h.position hi,h.count]
    simp only [word,wordAt_branch i hi]
    split
    · rfl
    · rw [BitVec.add_assoc]
      rfl
  · rw [count,h.count,Nat.mul_succ,word,word,BitVec.ofNat_add]
  · rw [view,mem,h.source,h.target];rfl

#print axioms AtWord.next

end Crypto.Kzg.G1Fft.ARM64
