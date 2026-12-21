import Proofs.KzgVerifyCellKzgProofBatch.X86RowReturn
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchScale

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def passed (s : Cpu) := Spill.scaled (Rows.gated .commitments s)

def accepted (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) :=
  done keys key (passed s)

structure Accepted (c : Context) (keys : Array KZGCommitment) (key : KZGCommitment) (s : Cpu) : Prop where
  gate : Rows.Return c .commitments true s
  multiply : PermittedAccesses c.auth (Rows.gated .commitments s) Spill.multiply (Spill.operand (Rows.gated .commitments s))
  search : Initial c keys key (passed s)

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment}

theorem Accepted.scale (h : Accepted c keys key s) :
    Spill.At c (Rows.gated .commitments s) := by
  obtain ⟨k,m,_⟩ := Rows.gate_frame .commitments s
  exact ⟨h.gate.position,Blocks.sameImage h.gate.image m,k.2.2.2.2.2.2.2.trans h.gate.live,h.multiply⟩

theorem Accepted.effect (h : Accepted c keys key s) :
    let u := accepted keys key s
    u.rip = c.base + BitVec.ofNat 64 (Rows.site .commitments).increment ∧ Arrays.Keep s u ∧
    (byteView u.mem) = changes (byteView s.mem) (reset (passed s)) keys key ∧
    second u = row s * 48#64 + s.regs.get .rbp := by
  obtain ⟨pc,keep,mem,q⟩ := h.search.run.effect
  obtain ⟨k,m,r⟩ := Rows.gate_frame .commitments s
  obtain ⟨_,_,w,_,bp,cur⟩ := Spill.effect h.scale.live
  have memory : (passed s).mem = s.mem := w.trans m
  refine ⟨pc,k.trans (h.scale.keep.trans keep),mem.trans (by rw [memory]),q.trans ?_⟩
  rw [passed,Spill.scaled,second,cur,bp,Spill.slot,k.1,k.2.2.1,m]
  rfl

theorem Accepted.paired (h : Accepted c keys key s) (g : Accepted c keys key t)
    (stack : s.regs.get .rsp = t.regs.get .rsp)
    (pub : Public keys (reset (passed s)) (reset (passed t))) :
    ∃ log, Spill.Path c s log (accepted keys key s) ∧
      Spill.Path c t log (accepted keys key t) ∧ log.length = 5 + cost keys key := by
  obtain ⟨log,l,r,n⟩ := h.gate.paired g.gate
  obtain ⟨tail,u,v,m⟩ := h.search.run.paired g.search.run pub
  have a := (Rows.gate_frame .commitments s).1.1
  have b := (Rows.gate_frame .commitments t).1.1
  obtain ⟨mid,x,y,j⟩ := h.scale.paired g.scale (a.trans (stack.trans b.symm))
  exact ⟨_,(Spill.lift l).append (x.append (Spill.lift u)),
    (Spill.lift r).append (y.append (Spill.lift v)),
    by rw [List.length_append,List.length_append,n,j,m]; omega⟩

#print axioms Accepted.effect
#print axioms Accepted.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
