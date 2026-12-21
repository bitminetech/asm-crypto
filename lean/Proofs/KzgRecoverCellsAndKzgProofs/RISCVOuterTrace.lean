import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOuterControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Crypto.RISCV64 (Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift br add)

theorem logs (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    events .test s = events .test t ∧ events .advance s = events .advance t := by
  simp [CPU.reg] at sp
  simp (config := {decide := true}) [events,code,observations,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,ins,lift,add,br,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,CPU.reg,CPU.put,CPU.advance,CPU.write,Width.store,pc,sp]

structure Access (c : Context) (b : Block) (s : CPU) : Prop where
  image : Installed c s
  grants : Grants c b s

theorem Access.path {b : Block} (h : Access c b s)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b)) : Path c s (events b s) (run b s) :=
  replay b s pc h.image h.grants

theorem length (b : Block) (s : CPU) : (events b s).length ≤ 8 := by
  cases b <;> exact of_decide_eq_true rfl

theorem test_trace (_h : At l v u ys i s) (_k : At l v w ys i t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    events .test s = events .test t := by
  exact (logs s t pc sp).1

theorem advance_trace (_h : At l v u ys i s) (_k : At l v w ys i t)
    (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    events .advance s = events .advance t := by
  exact (logs s t pc sp).2

#print axioms logs
#print axioms Access.path
#print axioms length
#print axioms test_trace
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Factors
