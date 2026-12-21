import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntranceRestore
import Proofs.KzgVerifyCellKzgProofBatch.RISCVJourneyBound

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


open Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Entrance (savedLink)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open Crypto.Baseline (BorrowScope)
open Challenge.Delivery (PublishedExit)

structure Restored (u s : CPU) : Prop where
  top : s.reg 2 = u.reg 2
  ret : s.pc = u.reg 1 &&& ~~~(1#64)
  saved : ∀ i : Fin 13, s.reg (frameSlot i.val).register = u.reg (frameSlot i.val).register


theorem restored (h : NoValue v u s ∨ PublishedExit l v u s) : Restored u s := by
  rcases h with h | h
  all_goals
    refine ⟨h.top,?_,?_⟩
    · rw [h.ret,savedLink]
    · intro i
      have eq := h.saved _ (frameSlot_mem i)
      rw [savedOffset,frameSlot_index,BitVec.ofNat_add,← BitVec.add_assoc] at eq
      have first : reservedStack u (locals .cell) + BitVec.ofNat 64 (locals .cell) =
          u.reg 2 - 112#64 := by
        change u.reg 2 - 288#64 + 176#64 = _
        bv_omega
      rw [first] at eq
      refine eq.trans ?_
      unfold stackMemory
      exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)


variable {img : Crypto.Kzg.CellChallenge.RISCV64.Image} {rom : Rom} {outer : BorrowScope}

theorem Journey.outcome {xs} (r : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) :
    Restored u s ∧ ∃ value, reference v = (s.reg 10,value) ∧
      ∀ b, value = some b → (Crypto.BlsPairingCheck.RISCV64.memory s).read64 l.result = if b then 1 else 0 := by
  have result := r.publish d
  refine ⟨restored result,?_⟩
  rcases result with h | h
  · exact ⟨none,h.ref,fun _ eq => by contradiction⟩
  obtain ⟨b,ok,word⟩ := h.answer
  refine ⟨some b,by rw [h.value,ok],?_⟩
  intro a eq
  exact Option.some.inj eq ▸ word

#print axioms restored
#print axioms Journey.outcome
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Validation
