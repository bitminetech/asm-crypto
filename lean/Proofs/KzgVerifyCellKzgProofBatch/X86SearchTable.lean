import Proofs.KzgVerifyCellKzgProofBatch.SearchTable
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchResolve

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

open Crypto.X86_64 (byteView_read64)

open SearchSlots (Separate)

structure Public (keys : Array KZGCommitment) (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  slots : ∀ i, entry s i = entry t i
  pointers : ∀ i < keys.size, pointer s i = pointer t i
  outside : ∀ i < keys.size, Separate (s.regs.get .rsp) (entry s i)
  current : second s = second t
  result : Block.destination s = Block.destination t

variable {c : Context} {s t : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment} {j : Nat}

theorem Miss.pointer_eq (h : Miss c keys key j s) (i : Nat) (sep : Separate (s.regs.get .rsp) (entry s i)) :
    pointer (advanced s) i = pointer s i := by
  have m := h.effect.2.2.1
  simp only [pointer,(h.addresses i).1,byteView_read64,m,sep.table]

theorem Public.advance (pub : Public keys s t)
    (h : Miss c keys key j s) (g : Miss c keys key j t) :
    Public keys (advanced s) (advanced t) := by
  obtain ⟨_,k,_,q,_⟩ := h.effect
  obtain ⟨_,w,_,r,_⟩ := g.effect
  refine ⟨k.1.trans (pub.stack.trans w.1.symm),?_,?_,?_,q.trans (pub.current.trans r.symm),?_⟩
  · intro i
    exact (h.addresses i).1.trans ((pub.slots i).trans (g.addresses i).1.symm)
  · intro i lt
    have sep := pub.outside i lt
    have other : Separate (t.regs.get .rsp) (entry t i) := by rw [← pub.stack,← pub.slots]; exact sep
    exact (h.pointer_eq i sep).trans ((pub.pointers i lt).trans (g.pointer_eq i other).symm)
  · intro i lt
    rw [k.1,(h.addresses i).1]
    exact pub.outside i lt
  · exact (h.addresses j).2.trans (pub.result.trans (g.addresses j).2.symm)

#print axioms Miss.pointer_eq
#print axioms Public.advance
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
