import Proofs.KzgRecoverCellsAndKzgProofs.RISCVPointLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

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

variable {l : Layout} {v : Input} {c : Context} {s t u r w z : CPU} {xs log tr : Log}
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Pointwise.Stage}

open Pointwise (Stage Buffers)
open Products (index)
open Duplicate (Core)
open FactorCall (Keep)
open Short (temp)
open Crypto.RISCV64 (Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift li mov add br)

structure Begin (p : Stage) (c : Context) (l : Layout) (v : Input) (u : CPU)
    (ys : List CosetEvals) (s : CPU) : Prop extends Core l v u ys s where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset p .init)
  buffers : Buffers l v ys.toArray p 0 s.mem
  ptr : Ptr p l v s

theorem beginTimes (h : Spectral.Evaluated c l v u ys s) :
    Begin .times c l v u ys s := by
  refine ⟨h.toCore,h.pc,?_,⟨h.root,h.dest,h.source⟩⟩
  refine ⟨?_,h.eval,fun _ => h.both.coeff⟩
  rw [Pointwise.first]
  exact h.both.extended

theorem Begin.init (h : Begin p c l v u ys s) :
    Head p c l v u ys 0 (move p .init s) := by
  have eq : Stable s (move p .init s) ∧ (move p .init s).mem = s.mem ∧
      index (move p .init s) = 0 ∧ (move p .init s).pc = s.pc + 2#64 := by
    simp (config := {decide := true}) [move,Stable,Factors.main,bank,index,execute,code,li,ins,lift,Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,CPU.advance,CPU.reg,CPU.put]
  obtain ⟨k,m,i,pc⟩ := eq
  refine ⟨⟨unchanged h.toCore m k.1 h.live,h.ptr.next k,i,?_⟩,?_⟩
  · rw [m];exact h.buffers
  · rw [pc,h.pc,BitVec.add_assoc]
    cases p <;> rfl

theorem Begin.trace (h : Begin p c l v u ys s) (g : Begin p c l v w ys t)
    (_top : (stack u).body = (stack w).body) :
    events p .init s = events p .init t := by
  have pc := h.pc.trans g.pc.symm
  simp (config := {decide := true}) [events,observations,code,li,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,pc]

#print axioms beginTimes
#print axioms Begin.init
#print axioms Begin.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.PointLoop
