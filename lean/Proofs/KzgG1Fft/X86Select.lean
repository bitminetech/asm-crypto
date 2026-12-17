import Proofs.KzgBatchInverse.Zero
import Proofs.KzgG1Fft.X86Slots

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

open Crypto.Kzg.BatchInverse (Outside scaled residue)

theorem point_address (r : Request) (i : Nat) :
    word i * 144#64 + r.vals = (pointSlot r.state i).base := by
  simp only [pointSlot,Crypto.HMACSHA256.regionSlice,Request.state,word,BitVec.ofNat_mul]
  rw [BitVec.mul_comm,BitVec.add_comm]

theorem select_mark (h : Mark r f base s (.phase (.butterfly c.d c.m c.j)))
    (l : Layout r f) (hc : c.Valid r.k) :
    let t := execute indices s
    Mark r f base t (.args .canonical c) ∧ Outside f.area (view s) (view t) ∧
      ∀ p, f.savedArea.Contains p → (view t).cells p = (view s).cells p := by
  have g := h.regs
  have p : PairRegs s c.d c.m c.j := h.data
  have a := indices_correct s g.live c hc l.valid.bound p.depth p.index p.stride
  obtain ⟨pc,mem,live,arg0,arg1,sp,vals,count,roots,idx,depth,stride⟩ := a
  have kept : Registers r f (execute indices s) :=
    ⟨live,sp.trans g.stack,vals.trans g.vals,count.trans g.count,roots.trans g.roots,g.space⟩
  obtain ⟨ptr,out,save⟩ := record_result (t := execute indices s) l g mem
  refine ⟨⟨kept,?_,show Selected _ _ _ _ .canonical from ⟨⟨⟨depth.trans p.depth,stride.trans p.stride⟩,
    idx.trans p.index⟩,ptr,?_⟩⟩,out,save⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · intro _
    constructor
    · rw [arg0,g.roots,scaled,BitVec.add_comm];rfl
    · rw [arg1,g.stack,scalar,localSlot,g.space]

theorem after_address (base : Address) (op : Site) (c : Cursor) :
    link base op = base + word (offset (afterCall c op)) := by cases op <;> rfl

def Params (r : Request) (f : Stack) (c : Cursor) (op : Site) (s : Cpu) :=
  s.regs.get .rdi = (op.first r f c).base ∧ s.regs.get .rsi = op.arg1 r f c ∧
  (op = .mul ∨ op = .diff ∨ op = .sum → s.regs.get .rdx = (op.dest r f c).base)

variable {op : Site}

theorem params (g : Registers r f s) (p : Selected r f s c op)
    (h : Prepared op s t) :
    Params r f c op t := by
  obtain ⟨u,v,w,_⟩ := h
  have low := p.ptr.low
  have high := p.ptr.high
  have args := p.args
  unfold Params
  rw [u,v,w]
  cases op
  · exact ⟨(args rfl).1,(args rfl).2,by simp⟩
  all_goals
    simp (config := {decide := true}) [first,second,third,Site.first,Site.arg1,Site.second,Site.dest,
      g.stack,g.vals,g.space,loSlot,hiSlot,mulSlot,buffer,scalar,localSlot,low,high,point_address]

#print axioms select_mark
#print axioms params

end Crypto.Kzg.G1Fft.X86_64
