import Proofs.KzgRecoverCellsAndKzgProofs.X86DuplicateCore

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Duplicate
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

open Short (firstBuffer workBuffer coeffBlock Both)
open Arena (VectorAt)
variable {b : Block} {y : Pipeline.Block}

open Factors (main)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.X86_64 (dataAccesses operandAccess)
open Crypto.HMACSHA256.X86_64 (localAccesses)

def setup (b : Block) (s : Cpu) := execute (code b) s
def events (b : Block) (s : Cpu) := rangeEvents (code b) s


theorem setup_effect (c : Context) (b : Block) (s : Cpu) (live : s.ms = none)
    (pc : s.rip = c.base + BitVec.ofNat 64 (offset b)) :
    let t := setup b s
    main t = main s ∧ t.mem = s.mem ∧ t.rip = c.base + BitVec.ofNat 64 (site b).loop ∧
    t.ms = s.ms ∧ t.flags.df = s.flags.df ∧ t.regs.get .rsi = s.regs.get .r13 + 786432#64 ∧
    t.regs.get .rdi = s.regs.get .r13 + 1048576#64 ∧ t.regs.get .rcx = 262144#64 := by
  cases b <;> simp only [setup,code,execute,List.foldl_cons,List.foldl_nil]
  all_goals simp (disch := first | exact live | decide | rfl) only [step_lea,step_mov_reg_imm]
  all_goals simp (config := {decide := true}) [main,bank,Regs.get_set_ne,Value.trunc,
    Value.writeView,Size.mask,site,offset,Move.Site.loop,pc,BitVec.add_assoc,fromReg,Ea.offset]

theorem setup_trace (b : Block) (s t : Cpu) (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) : events b s = events b t := by
  simp only [events,code,rangeEvents]
  simp (disch := first | exact ls | exact lt | decide | rfl) only [step_lea]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess,pc]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Duplicate
