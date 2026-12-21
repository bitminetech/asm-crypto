import Proofs.KzgRecoverCellsAndKzgProofs.X86PointOps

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

def move (p : Stage) (b : Block) (s : Cpu) := execute (code p b) s
def events (p : Stage) (b : Block) (s : Cpu) := rangeEvents (code p b) s

theorem prepared (p : Stage) (s : Cpu) (live : s.ms = none) :
    let t := move p .prepare s
    Keep s t ∧ t.mem = s.mem ∧ t.rip = s.rip + 17#64 ∧
    t.regs.get .r13 + 1582112#64 = s.regs.get .r13 + 1582112#64 ∧
    t.regs.get .rdi = (s.regs.get .r13 + 262144#64) + (index s <<< 5) := by
  simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
  simp (disch := first | exact live | decide | rfl) only [step_lea,load_word_effect,step_shift_reg_nonzero]
  simp (config := {decide := true}) [Keep,index,Cpu.getReg,Value.trunc_q,Value.writeView_q,
    Regs.get_set_ne,Regs.get_set_same,Ea.offset,Scale.toVal,Flags.shiftCount,live,BitVec.add_assoc]
  bv_omega

theorem prepare_trace (p : Stage) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    events p .prepare s = events p .prepare t := by
  simp (config := {decide := true}) [events,code,rangeEvents,localAccesses,dataAccesses,operandAccess,
    X86.step,Cpu.stopped,ls,lt,Cpu.writeOperand,Cpu.setReg,Cpu.setFlags,Cpu.setRip,loadWord,fromReg,
    Ea.addr,Ea.offset,Size.bytes,pc,sp]

#print axioms prepared
#print axioms prepare_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.PointLoop
