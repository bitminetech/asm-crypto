import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCellSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.RISCV64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : CPU}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List (List Crypto.RISCV64.Access)}


open Crypto.Kzg.BatchImages.RISCV64
open Blocks (Restored returned returnLog)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)

structure Exit (c : Context) (u s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore)
  top : s.reg 2 = (stack u).body
  slots : Slots u s
  image : Installed c s
  access : Blocks.Allowed c .restore s

theorem Exit.path (h : Exit c u s) : Path c s (returnLog s) (returned s) := by
  exact Blocks.step .restore h.pc h.image h.access

theorem Exit.effect (h : Exit c u s) :
    Restored u (returned s) ∧ (returned s).reg 10 = s.reg 10 ∧ (returned s).mem = s.mem := by
  obtain ⟨rc,stk,ret,memory,regs⟩ := leave_effect .recover s
  have fb : s.reg 2 + BitVec.ofNat 64 (locals .recover) = u.reg 2 - 112#64 := by
    rw [h.top]
    change u.reg 2 - 128#64 + 16#64 = _
    bv_omega
  rw [fb,h.slots.link] at ret
  have back : (stack u).body + BitVec.ofNat 64 (locals .recover + 112) = u.reg 2 :=
    BitVec.sub_add_cancel (u.reg 2) 128#64
  rw [h.top,back] at stk
  refine ⟨⟨stk,ret,?_⟩,rc,memory⟩
  intro i
  have eq := regs _ (frameSlot_mem i)
  change s.reg 2#5 + BitVec.ofNat 64 (locals .recover) = u.reg 2 - 112#64 at fb
  rw [frameSlotAddress,savedOffset,frameSlot_index,BitVec.ofNat_add,← BitVec.add_assoc,fb] at eq
  exact eq.trans (h.slots i)

theorem Exit.trace (h : Exit c u s) (g : Exit c w t)
    (stk : u.reg 2 = w.reg 2) :
    returnLog s = returnLog t := by
  have eq : stack u = stack w := by simp only [stack,stk]
  have sp := h.top.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans g.top.symm)
  have pc := h.pc.trans g.pc.symm
  have logs := ExitTrace.return_events _ _ pc sp
  rw [Blocks.log,Blocks.log] at logs
  exact logs

#print axioms Exit.path
#print axioms Exit.effect
#print axioms Exit.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Rows
