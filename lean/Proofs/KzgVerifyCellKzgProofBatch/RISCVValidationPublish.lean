import Proofs.KzgVerifyCellKzgProofBatch.RISCVValidationExit

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Crypto.RISCV64 (CPU)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.RISCV64 (Access)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Challenge.Delivery (SavedExit)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute frameSlotAddress savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (stackMemory locals)


open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.Poly1305.RISCV64 (observations)
structure NoValue (v : Input) (u s : CPU) : Prop where
  ref : reference v = (s.reg 10,none)
  top : s.reg 2 = u.reg 2
  ret : s.pc = (stackMemory u).read64 (u.reg 2 - 112#64) &&& ~~~(1#64)
  saved : ∀ i ∈ frameSlots, s.reg i.register = (stackMemory u).read64 (reservedStack u (locals .cell) + savedOffset (locals .cell) i)

theorem Rejected.publish (h : Rejected c v u s) (r : Restore u s c) :
    NoValue v u (returned s) ∧ (returned s).mem = s.mem := by
  have back : s.reg 2 + BitVec.ofNat 64 (locals .cell) = u.reg 2 - 112#64 := by
    rw [h.top]
    change u.reg 2 - 288#64 + 176#64 = _
    bv_omega
  obtain ⟨val,top,ret,mem,saved⟩ := leave_effect .cell s
  refine ⟨⟨?_,top.trans ?_,ret.trans ?_,?_⟩,mem⟩
  · rw [returned,val,h.ref]
  · rw [h.top]
    change u.reg 2 - 288#64 + 288#64 = _
    bv_omega
  · rw [back,r.save.link]
  · intro i hit
    refine (saved i hit).trans ?_
    have eq : frameSlotAddress (locals .cell) s i = reservedStack u (locals .cell) + savedOffset (locals .cell) i := by
      unfold frameSlotAddress
      rw [show s.reg 2#5 = (stack u).body from h.top]
      rfl
    rw [eq,r.save.slots i hit]

#print axioms Rejected.publish
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
