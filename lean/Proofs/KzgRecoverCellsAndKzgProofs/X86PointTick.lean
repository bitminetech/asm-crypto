import Proofs.KzgRecoverCellsAndKzgProofs.X86PointPrepare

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

open Rows (addr inc increased)

private theorem compared (s : Cpu) (live : s.ms = none) :
    X86.step ⟨.bin .cmp .q (.mem (fromReg .rsp 8)) (.imm 8192),9⟩ s =
      {s with flags := Flags.sub .q (index s) 8192 s.flags, rip := s.rip + 9#64} := by
  simp (config := {decide := true}) [X86.step,Cpu.stopped,live,Cpu.readOperand,Cpu.readMem,
    Value.trunc_q,Cpu.setFlags,Cpu.setRip,index,fromReg,Ea.addr,Ea.offset,BitVec.add_comm]

theorem advance_effect (p : Stage) (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + (-81#64)) = true) :
    let t := move p .next s
    Keep s t ∧ t.mem = s.mem.writeSize .q (addr s) (index s + 1) ∧
    t.rip = s.rip + (if (index s + 1).toNat < 8192 then (-81#64) else 17#64) := by
  have ops : code p .next = [inc,⟨.bin .cmp .q (.mem (fromReg .rsp 8)) (.imm 8192),9⟩,
    ⟨.jcc .b (-98#64),2⟩] := rfl
  simp only [move,ops,execute,List.foldl_cons,List.foldl_nil]
  rw [increased _ live,compared _ (by exact live),
    step_jcc _ _ (by exact live) (fun _ => by simp only [BitVec.add_assoc];exact target)]
  simp (config := {decide := true}) [Keep,Value.uval,index,Rows.index,addr,Crypto.X86_64.read64_write64,BitVec.add_assoc]
  split <;> simp_all

theorem advance_trace (p : Stage) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events p .next s = events p .next t := by
  simp (config := {decide := true}) [events,code,rangeEvents,localAccesses,dataAccesses,operandAccess,
    X86.step,Cpu.stopped,ls,lt,Cpu.setRip,Cpu.setFlags,Cpu.writeOperand,Cpu.writeMem,
    fromReg,Ea.addr,Ea.offset,Size.bytes,pc,sp]

#print axioms advance_effect
#print axioms advance_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
