import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroInit

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
open Blocks (Context Installed Path)
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (br ins lift li add)

variable {c : Context} {s t : CPU} {q : Address} {n : Nat}

open Crypto.BlsXmd.RISCV64 (mov)

def Site.delta (a : Site) : Address := BitVec.ofNat 64 (Arena.offset a.area)

def baseReg : Site → CPU → Address
  | .extended, s => s.reg 26
  | .coefficients, s => s.reg 25

def setup (a : Site) (s : CPU) := execute (code a) s

theorem setup_effect (a : Site) (s : CPU) :
    Transform.Keep s (setup a s) ∧ (setup a s).mem = s.mem ∧
    ptr (setup a s) = s.reg 20 + a.delta ∧ left (setup a s) = 262144#64 ∧
    baseReg a (setup a s) = s.reg 20 + a.delta ∧ (setup a s).pc = s.pc + (match a with | .extended => 12#64 | .coefficients => 14#64) := by
  cases a <;> simp (config := {decide := true}) [setup,code,baseReg,Site.delta,Site.area,Arena.offset,execute,ins,lift,mov,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,CPU.reg,CPU.put,CPU.write,CPU.advance,Transform.Keep,left,ptr,BitVec.add_assoc]
  exact BitVec.add_comm _ _

theorem setup_trace (a : Site) (s t : CPU) (pc : s.pc = t.pc) :
    observations (code a) s = observations (code a) t := by
  cases a <;> simp (config := {decide := true}) [observations,code,ins,lift,mov,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,CPU.advance,CPU.put,pc]

#print axioms setup_effect
#print axioms setup_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
