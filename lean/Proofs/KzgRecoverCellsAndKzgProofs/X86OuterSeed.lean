import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterLoop

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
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


open Crypto.Kzg.CellChallenge.X86_64 (storeQ store_effect)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

theorem seed (s : Cpu) (live : s.ms = none) :
    let t := run .seed s
    Same s t ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp + 24#64) (s.regs.get .r8) ∧
    t.regs.get .rcx = s.rip + 4547#64 ∧ t.regs.get .rdx = s.regs.get .r13 + 1576960#64 ∧
    t.rip = s.rip + 22#64 := by
  simp only [run,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [store_effect,step_lea]
  simp (config := {decide := true}) [Value.writeView_q,
    fromReg,Ea.offset,Regs.get_set_ne,BitVec.add_assoc]
  constructor <;> simp (config := {decide := true}) [main,bank,Regs.get_set_ne]

theorem seed_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events .seed s = events .seed t := by
  simp only [events,code,rangeEvents]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [store_effect,step_lea]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,pc,sp,storeQ,
    fromReg,Ea.addr,Ea.offset,Size.bytes]

#print axioms seed
#print axioms seed_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
