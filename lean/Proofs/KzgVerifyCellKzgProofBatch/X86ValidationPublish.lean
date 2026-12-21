import Proofs.KzgVerifyCellKzgProofBatch.X86ValidationExit

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput)
open Entrance.Rows (Counter Path)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.X86_64 (Event)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Challenge.Delivery (SavedExit)
open X86 (canonical)
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.BatchImages.X86_64 (stackMemory locals)


open Crypto.Kzg.BatchImages.X86_64 (leave leave_effect)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
structure NoValue (v : Input) (u s : Cpu) : Prop where
  ref : reference v = (s.regs.get .rax,none)
  live : s.ms = none
  top : s.regs.get .rsp = u.regs.get .rsp + 8#64
  ret : s.rip = (stackMemory .cell u).readSize .q (u.regs.get .rsp)
  saved : ∀ i : Fin 6, s.regs.get (Crypto.X86_64.savedReg i) = (stackMemory .cell u).readSize .q (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem Rejected.publish (h : Rejected c v u s) (r : Restore u s c) (entry : Entry l v u) :
    NoValue v u (returned s) ∧ (returned s).mem = s.mem := by
  have slot : s.regs.get .rsp + locals .cell = u.regs.get .rsp - 48#64 := by
    rw [h.top]
    change u.regs.get .rsp - 248#64 + 200#64 = _
    bv_omega
  have back : s.regs.get .rsp + locals .cell + 48#64 = u.regs.get .rsp := by
    rw [slot]
    bv_omega
  have can : canonical (s.mem.readSize .q (s.regs.get .rsp + locals .cell + 48#64)) = true := by
    rw [back,r.save.link]
    exact entry.link
  obtain ⟨val,live,_,top,ret,mem,saved⟩ := leave_effect .cell s h.live can
  refine ⟨⟨?_,live,top.trans ?_,ret.trans ?_,?_⟩,mem⟩
  · rw [returned,val,h.ref]
  · rw [slot]
    bv_omega
  · rw [back,r.save.link]
  · intro i
    refine (saved i).trans ?_
    rw [slot,r.save.slots]

#print axioms Rejected.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
