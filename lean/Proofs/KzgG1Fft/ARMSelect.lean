import Proofs.KzgBatchInverse.Zero
import Proofs.KzgG1Fft.ARMBank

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

abbrev view (s : State) := s.mem

open Crypto.Kzg.BatchInverse (Outside scaled residue)

theorem point_address (r : Request) (i : Nat) :
    word i * 144#64 + r.vals = (pointSlot r.state i).base := by
  simp only [pointSlot,Crypto.HMACSHA256.regionSlice,Request.state,word,BitVec.ofNat_mul]
  rw [BitVec.mul_comm,BitVec.add_comm]

theorem select_mark (h : Mark r f base s (.phase (.butterfly c.d c.m c.j)))
    (l : Layout r f) (hc : c.Valid r.k) (space : bias f = 0) :
    let t := runDecoded indices s
    Mark r f base t (.args .canonical c) ∧ Outside f.area (view s) (view t) ∧
      ∀ p, f.savedArea.Contains p → (view t).cells p = (view s).cells p := by
  have g := h.regs
  have p : PairRegs s c.d c.m c.j := h.data
  have a := indices_correct s c hc l.valid.bound p.depth p.index p.stride
  obtain ⟨live,sp,mem,pc,low,high,arg0,arg1,vals,count,roots,stk,depth,stride,idx,_⟩ := a
  have kept : Registers r f (runDecoded indices s) :=
    ⟨live.trans g.live,sp.trans g.stack,vals.trans g.vals,count.trans g.count,roots.trans g.roots,stk.trans g.space⟩
  have ptr : Pointers r f (runDecoded indices s) c true := ⟨low,high⟩
  have out : Outside f.area (view s) (view (runDecoded indices s)) :=
    fun _ _ => by rw [view,view,mem]
  have save : ∀ p, f.savedArea.Contains p → (view (runDecoded indices s)).cells p = (view s).cells p :=
    fun _ _ => by rw [view,view,mem]
  refine ⟨⟨kept,?_,show Selected _ _ _ _ .canonical from ⟨⟨⟨depth.trans p.depth,stride.trans p.stride⟩,
    idx.trans p.index⟩,ptr,?_⟩⟩,out,save⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · intro _
    constructor
    · rw [arg0,g.roots,scaled];rfl
    · rw [arg1,g.space,scalar,localSlot,space]

theorem after_address (base : Address) (op : Site) (c : Cursor) :
    link base op = base + word (offset (afterCall c op)) := by cases op <;> rfl

def Params (r : Request) (f : Stack) (c : Cursor) (op : Site) (s : State) :=
  s.readReg64 .x0 = (op.first r f c).base ∧ s.readReg64 .x1 = op.arg1 r f c ∧
  (op = .mul ∨ op = .diff ∨ op = .sum → s.readReg64 .x2 = (op.dest r f c).base)

variable {op : Site}

theorem params (g : Registers r f s) (p : Selected r f s c op)
    (h : Prepared op s t) (space : bias f = 0) :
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
      g.stack,g.vals,g.space,space,loSlot,hiSlot,mulSlot,buffer,scalar,localSlot,low,high,point_address]

#print axioms select_mark
#print axioms params

end Crypto.Kzg.G1Fft.ARM64
