import Proofs.KzgRecoverCellsAndKzgProofs.X86OuterReady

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
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

theorem count (s : Cpu) (live : s.ms = none) :
    let t := run .count s
    Same s t ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp + 16#64) (index s) ∧
    t.regs.get .r12 = s.regs.get .r12 ∧ t.rip = s.rip + 10#64 := by
  simp only [run,code,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ live,store_effect _ _ _ _ _ (by exact live)]
  simp (config := {decide := true}) [Regs.get_set_ne,index,BitVec.add_assoc]
  constructor <;> simp (config := {decide := true}) [main,bank,Regs.get_set_ne]

theorem count_trace (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events .count s = events .count t := by
  simp only [events,code,rangeEvents,load_word_effect _ _ _ _ _ ls,load_word_effect _ _ _ _ _ lt]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,loadWord,storeQ,fromReg,
    Ea.addr,Ea.offset,Regs.get_set_ne,Size.bytes,pc,sp]

#print axioms count
#print axioms count_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
