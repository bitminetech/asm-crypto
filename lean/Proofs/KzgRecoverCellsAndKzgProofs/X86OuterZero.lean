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


open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

theorem zero (s : Cpu) (live : s.ms = none) :
    let t := run .zero s
    Same s t ∧ t.mem = s.mem.writeSize .q (s.regs.get .rsp + 8#64) 0 ∧ t.rip = s.rip + 9#64 := by
  have eq : run .zero s = {s with mem := s.mem.writeSize .q (s.regs.get .rsp + 8#64) 0, rip := s.rip + 9#64} := by
    exact Crypto.Kzg.Challenge.X86_64.store_imm_q s .rsp 8#64 0 9 live
  rw [eq]
  exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩

theorem zero_trace (s t : Cpu) (_ls : s.ms = none) (_lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events .zero s = events .zero t := by
  simp (config := {decide := true}) [events,code,rangeEvents,localAccesses,dataAccesses,operandAccess,
    pc,sp,fromReg,Ea.addr,Ea.offset,Size.bytes]

#print axioms zero
#print axioms zero_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Factors
