import Proofs.KzgRecoverCellsAndKzgProofs.X86PointLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)
open Transform (Log)
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Bls (Fr)
open Arena (area Impact)
open Short (Domain Holds polynomial digit value)
open Pipeline (absent)
open Crypto.X86_64 (byteView)

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : Cpu} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)
open Crypto.ChaCha20.X86_64 (fromReg below)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.HMACSHA256.X86_64 (localAccesses)
open Crypto.X86_64 (dataAccesses operandAccess)

structure Begin (p : Stage) (c : Context) (l : Layout) (v : Input) (u : Cpu)
    (ys : List CosetEvals) (s : Cpu) : Prop extends Core l v u ys s where
  pc : s.rip = c.base + BitVec.ofNat 64 (offset p .init)
  buffers : Buffers l v ys.toArray p 0 (byteView s.mem)
  ptr : Ptr p l v s

theorem beginTimes (h : Spectral.Evaluated c l v u ys s) :
    Begin .times c l v u ys s := by
  refine ⟨h.toCore,h.pc,?_,⟨by intro e;cases e⟩⟩
  refine ⟨?_,h.eval,fun _ => h.both.coeff⟩
  rw [Pointwise.first]
  exact h.both.extended

theorem Begin.init (h : Begin p c l v u ys s) :
    Head p c l v u ys 0 (move p .init s) := by
  have eq : move p .init s =
      {s with mem := s.mem.writeSize .q (Rows.addr s) 0, rip := s.rip + 9#64} :=
    Crypto.Kzg.Challenge.X86_64.store_imm_q s .rsp 8#64 0 9 h.live
  have k : Keep s (move p .init s) := by rw [eq];simp [Keep]
  refine ⟨setIndex h.toCore (h.ptr.next k) k h.buffers (by rw [eq];rfl),?_⟩
  rw [eq]
  change s.rip + 9#64 = _
  rw [h.pc,BitVec.add_assoc]
  cases p <;> rfl

theorem Begin.trace (h : Begin p c l v u ys s) (g : Begin p c l v w ys t)
    (top : (stack u).body = (stack w).body) :
    events p .init s = events p .init t := by
  have pc := h.pc.trans g.pc.symm
  have sp := h.sp.trans (top.trans g.sp.symm)
  exact Rows.initTrace pc sp

#print axioms beginTimes
#print axioms Begin.init
#print axioms Begin.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
