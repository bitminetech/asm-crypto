import Proofs.KzgRecoverCellsAndKzgProofs.X86RowFlow
import Proofs.KzgChallenge.X86Setup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open Crypto.X86_64 (byteView dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.Kzg.Challenge.X86_64 (store_imm_q)

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {i : Nat}

def first (s : Cpu) := execute (code .init) s
def again (s : Cpu) := execute (code .back) s

theorem Held.beginRows (h : Held l v u s) (pos : s.rip = c.base + 173#64) :
    Row l v u 0 (first s) ∧ (first s).rip = c.base + 182#64 ∧
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (first s).mem) := by
  simp only [first,code,execute,List.foldl_cons,List.foldl_nil,fromReg,store_imm_q _ _ _ _ _ h.live]
  have out := h.write (t := {s with mem := s.mem.writeSize .q (addr s) 0, rip := s.rip + 9#64})
    (i := 0) rfl h.live rfl
  refine ⟨out.1,?_,out.2⟩
  change s.rip + 9#64 = _
  rw [pos,BitVec.add_assoc]
  rfl

theorem Row.advance (h : Row l v u i s) (pos : s.rip = c.base + 226#64)
    (target : canonical (c.base + 182#64) = true) :
    Row l v u (i+1) (again s) ∧ (again s).rip = c.base + 182#64 ∧
    Layout.StackOnly (stack u) (byteView s.mem) (byteView (again s).mem) := by
  rw [again,Rows.advance s h.live (by rw [pos,BitVec.add_assoc]; exact target),increased _ h.live]
  have val : index s + 1 = BitVec.ofNat 64 (i+1) := by rw [h.current,BitVec.ofNat_add]; rfl
  rw [val]
  have out := h.write (t := {X86.step inc s with rip := s.rip + (-44#64)})
    (i := i+1) (by rw [increased s h.live]) (by rw [increased s h.live];exact h.live)
    (by rw [increased s h.live,val])
  rw [increased s h.live,val] at out
  refine ⟨out.1,?_,out.2⟩
  change s.rip + (-44#64) = _
  rw [pos,BitVec.add_assoc]
  rfl

theorem initTrace (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    rangeEvents (code .init) s = rangeEvents (code .init) t := by
  simp (config := {decide := true}) [rangeEvents,code,fromReg,pc,sp,localAccesses,
    dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

#print axioms Held.beginRows
#print axioms Row.advance
#print axioms initTrace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
