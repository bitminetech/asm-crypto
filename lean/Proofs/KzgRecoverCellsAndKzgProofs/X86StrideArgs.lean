import Proofs.KzgRecoverCellsAndKzgProofs.X86StrideState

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

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

theorem init (s : Cpu) (live : s.ms = none) :
    let t := move .init s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = 0 ∧ t.rip = s.rip + 2#64 := by
  simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
  rw [step_xor_reg_reg _ _ _ live]
  simp (config := {decide := true}) [FactorCall.Keep,index,Regs.get_set_ne,Value.trunc,Value.writeView,Size.mask]

theorem args (s : Cpu) (live : s.ms = none) :
    let t := move .args s
    FactorCall.Keep s t ∧ t.mem = s.mem ∧ index t = index s ∧ t.rip = s.rip + 30#64 ∧
    t.regs.get .rsi = s.regs.get .r13 + (index s <<< 5) + 1576960#64 ∧
    t.regs.get .rdi = s.regs.get .r13 + (index s <<< 11) + 786432#64 := by
  simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [step_mov_reg_reg,step_lea,step_shift_reg_nonzero]
  simp (config := {decide := true}) [FactorCall.Keep,index,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,Scale.toVal,Flags.shiftCount,BitVec.add_assoc]

#print axioms init
#print axioms args
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Stride
