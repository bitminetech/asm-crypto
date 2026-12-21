import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntranceRestore
import Proofs.KzgVerifyCellKzgProofBatch.ARMJourneyBound

set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 4800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
open Entrance
open Entrance.Blocks (Context ScreenPath NoOutput Path)
open Entrance.Rows (Counter)
open Arm64 (State)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {c : Context} {l : Layout} {v : Input} {s t u w z : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

open Challenge.Delivery (SavedExit)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
open Crypto.Kzg.BatchImages.ARM64


open Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Entrance (savedLink)
open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Crypto.Baseline (BorrowScope)
open Challenge.Delivery (PublishedExit)

structure Restored (u s : State) : Prop where
  top : s.sp = u.sp
  ret : s.pc = u.readReg64 .lr
  live : s.status = .Running
  saved : ∀ i : Fin 12, s.readReg64 (savedRegister i.val) = u.readReg64 (savedRegister i.val)


theorem restored (h : NoValue v u s ∨ PublishedExit l v u s) : Restored u s := by
  rcases h with h | h
  all_goals
    refine ⟨h.top,?_,h.live,?_⟩
    · rw [h.ret,savedLink]
    · intro i
      rw [h.saved]
      unfold frameMem
      exact writeWords_word _ _ _ 12 i.val i.isLt (by decide)


variable {img : Crypto.Kzg.CellChallenge.ARM64.Image} {rom : Rom} {outer : BorrowScope}

theorem Journey.outcome {xs} (r : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) :
    Restored u s ∧ ∃ value, reference v = (s.readReg64 .x0,value) ∧
      ∀ b, value = some b → (Crypto.BlsPairingCheck.ARM64.memory s).read64 l.result = if b then 1 else 0 := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Validation
