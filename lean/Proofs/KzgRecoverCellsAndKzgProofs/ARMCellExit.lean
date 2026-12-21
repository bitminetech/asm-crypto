import Proofs.KzgRecoverCellsAndKzgProofs.ARMCellSlots

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed Path)

open EthLib.Cryptography.Kzg (CosetEvals cellToCosetEvals)
open CellRow (Checked make)
open Parse (child target Start)
open Crypto.Kzg.BlobToPoly.ARM64 (CellVerifierSite SerialResult)

variable {c : Context} {l : Layout} {v : Input} {u w s t z q : State}
  {ys : List CosetEvals} {y : CosetEvals} {xs args body : List InstructionObservation}


open Crypto.Kzg.BatchImages.ARM64
open Blocks (Restored returned returnLog)


structure Exit (c : Context) (u s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (Blocks.offset .restore)
  top : s.sp = (stack u).body
  slots : Slots u s
  image : Installed c s
  live : s.status = .Running
  read : ExitTrace.Readable s

theorem Exit.path (h : Exit c u s) : Path c s (returnLog s) (returned s) := by
  exact Blocks.step .restore h.pc h.image ((leave_effect .recover s h.read.1 h.read.2).2.1.trans h.live)

theorem Exit.effect (h : Exit c u s) :
    Restored u (returned s) ∧ (returned s).readReg64 .x0 = s.readReg64 .x0 ∧ (returned s).mem = s.mem := by
  have fb : frameBase .recover s = u.sp - 96#64 := h.top
  obtain ⟨rc,ok,stk,ret,memory,regs⟩ := leave_effect .recover s h.read.1 h.read.2
  rw [fb,BitVec.sub_add_cancel] at stk
  rw [fb,h.slots.link] at ret
  rw [fb] at regs
  exact ⟨⟨stk,ret,ok.trans h.live,fun i => (regs i).trans (h.slots i)⟩,rc,memory⟩

theorem Exit.trace (h : Exit c u s) (g : Exit c w t)
    (stk : u.sp = w.sp) (link : u.readReg64 .lr = w.readReg64 .lr) :
    returnLog s = returnLog t := by
  have eq : stack u = stack w := by simp only [stack,stk]
  have sp := h.top.trans ((congrArg Crypto.BlsMillerLoop.Stack.body eq).trans g.top.symm)
  have pc := h.pc.trans g.pc.symm
  have addr : s.mem.read64 (s.sp + 8#64) = t.mem.read64 (t.sp + 8#64) := by
    rw [h.top,g.top]
    exact h.slots.link.trans (link.trans g.slots.link.symm)
  rw [returnLog,returnLog,ExitTrace.return_events _ h.read,ExitTrace.return_events _ g.read,addr,pc,sp]

#print axioms Exit.path
#print axioms Exit.effect
#print axioms Exit.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
