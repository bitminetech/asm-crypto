import Proofs.KzgRecoverCellsAndKzgProofs.RISCVTransformPass

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path)
open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins lift mov add)

theorem extension_launch (c : Context) (b : Step) (s : CPU) :
    (launch c b s).reg 26 = s.reg 26 := by
  cases b <;> simp (config := {decide := true}) [launch,Calls.entered,args,execute,code,ins,lift,mov,add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,
    CPU.put,CPU.advance,CPU.reg]

variable {c : Context} {s t : CPU} {xs tr : Log}

theorem Reversal.extension_ptr {j : Second c s} (r : Reversal j xs tr t) : t.reg 26 = s.reg 26 := by
  have back := r.body.back
  rw [j.machine] at back
  exact back.saved9.trans (extension_launch _ _ _)

theorem Natural.extension_ptr {j : First .small c s} (r : Natural j xs tr t) :
    t.reg 26 = s.reg 26 :=
  r.body.back.saved9.trans (extension_launch _ _ _)

#print axioms extension_launch
#print axioms Reversal.extension_ptr
#print axioms Natural.extension_ptr
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Transform
