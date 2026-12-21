import Proofs.KzgRecoverCellsAndKzgProofs.X86CellSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.X86_64 (CellVerifierSite SerialResult)
open Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Parse (ParserGrant)
open Crypto.X86_64 (byteView)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : Cpu}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List Crypto.X86_64.Event}


open Crypto.Kzg.BatchImages.X86_64
open Blocks (Restored returned returnLog)
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance (savedLink)

structure Exit (c : Context) (u s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (Blocks.offset .restore)
  top : s.regs.get .rsp = (stack u).body
  slots : Slots u s
  image : Installed c s
  live : s.ms = none
  link : s.mem.readSize .q (u.regs.get .rsp) = u.mem.readSize .q (u.regs.get .rsp)
  target : canonical (u.mem.readSize .q (u.regs.get .rsp)) = true
  access : Blocks.Allowed c .restore s

theorem Exit.path (h : Exit c u s) : Path c s (returnLog s) (returned s) := by
  exact Blocks.step .restore h.pc h.image h.access

theorem Exit.effect (h : Exit c u s) :
    Restored u (returned s) ∧ (returned s).regs.get .rax = s.regs.get .rax ∧ (returned s).mem = s.mem := by
  have fb : s.regs.get .rsp + locals .recover = u.regs.get .rsp - 48#64 := by
    rw [h.top]
    change u.regs.get .rsp - 88#64 + 40#64 = _
    bv_omega
  obtain ⟨rc,live,_,stk,ret,memory,regs⟩ := leave_effect .recover s h.live
    (by rw [fb,BitVec.sub_add_cancel,h.link]; exact h.target)
  rw [fb] at stk regs
  rw [fb,BitVec.sub_add_cancel,h.link] at ret
  exact ⟨⟨stk.trans (by bv_omega),ret,live,fun i => (regs i).trans (h.slots i)⟩,rc,memory⟩

theorem Exit.trace (h : Exit c u s) (g : Exit c w t)
    (stk : u.regs.get .rsp = w.regs.get .rsp) :
    returnLog s = returnLog t := by
  have eq : stack u = stack w := by simp only [stack,stk]
  have sp := h.top.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans g.top.symm)
  have pc := h.pc.trans g.pc.symm
  rw [returnLog,returnLog,ExitTrace.return_events _ h.live,ExitTrace.return_events _ g.live,pc,sp]

#print axioms Exit.path
#print axioms Exit.effect
#print axioms Exit.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Rows
