import Proofs.KzgRecoverCellsAndKzgProofs.RISCVGapControl

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Crypto.RISCV64 (Instruction Width Branch)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (ins lift br)

def Stable (s t : CPU) : Prop :=
  bank t = bank s ∧ t.reg 23 = s.reg 23 ∧ t.reg 27 = s.reg 27 ∧ t.reg 26 = s.reg 26

def Keep (s t : CPU) := Stable s t ∧ t.mem = s.mem ∧ t.reg 13 = s.reg 13 ∧ t.reg 8 = s.reg 8

def slot (s : CPU) := (s.reg 14 <<< 3) + s.reg 18
def move (b : Block) (s : CPU) := execute (code b) s
def blockLog (b : Block) (s : CPU) := observations (code b) s
def hit (s : CPU) := (s.mem.read64 (slot s)).toNat = (s.reg 13).toNat
instance (s : CPU) : Decidable (hit s) := by unfold hit; infer_instance

theorem effect (s : CPU) :
    let t := move .find s
    Keep s t ∧ t.reg 14 = s.reg 14 ∧
    t.pc = s.pc + (if hit s then 30#64 else 14#64) := by
  simp (config := {decide := true}) [move,code,Keep,Stable,bank,hit,slot,execute,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    Width.load,CPU.reg,CPU.put,CPU.advance,Branch.taken,BitVec.toNat_inj,BitVec.add_assoc]
  split <;> simp_all

#print axioms effect
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Scan
