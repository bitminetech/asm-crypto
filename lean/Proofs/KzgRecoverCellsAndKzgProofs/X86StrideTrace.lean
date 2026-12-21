import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideControl
import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideArgs

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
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
  {ys : List CosetEvals} {i j : Nat} {x : Fr} {p : Array Fr}

open Short (full sparse target)
open Arena (VectorAt)

open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

theorem trace (b : Block) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (_test : b = .test → index s = index t ∧ bound s = bound t) :
    events b s = events b t := by
  cases b
  · simp (config := {decide := true}) [events,code,rangeEvents,localAccesses,dataAccesses,operandAccess,pc]
  · exact (Control.same_trace s t ls lt pc sp).1
  · simp only [events,code,rangeEvents]
    simp (disch := first | exact ls | exact lt | decide | rfl) only [step_mov_reg_reg,step_lea,step_shift_reg_nonzero]
    simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,pc]
  · exact (Control.same_trace s t ls lt pc sp).2

#print axioms trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
