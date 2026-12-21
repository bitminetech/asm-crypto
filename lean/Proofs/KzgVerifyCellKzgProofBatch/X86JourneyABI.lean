import Proofs.KzgVerifyBlobKzgProofBatch.X86EntranceRestore
import Proofs.KzgVerifyCellKzgProofBatch.X86JourneyBound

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


open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Entrance (savedLink)
open Crypto.HMACSHA256.X86_64 (pushedMemory frame_saved_memory frame_saved_word)
open Crypto.X86_64 (savedReg byteView_write64)
open Crypto.Kzg.VerifyBlobKzgProofBatch

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Crypto.Baseline (BorrowScope)
open Challenge.Delivery (PublishedExit)

structure Restored (u s : Cpu) : Prop where
  top : s.regs.get .rsp = u.regs.get .rsp + 8#64
  ret : s.rip = u.mem.readSize .q (u.regs.get .rsp)
  live : s.ms = none
  saved : ∀ i : Fin 6, s.regs.get (savedReg i) = u.regs.get (savedReg i)

theorem above (u : Cpu) (offset : Fin 49) :
    (stackMemory .cell u).readSize .q (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 offset.val) =
    (pushedMemory u 6).readSize .q (u.regs.get .rsp - 48#64 + BitVec.ofNat 64 offset.val) := by
  have atSlot : Crypto.Poly1305.X86_64.callerStack u (locals .cell) + 112 =
      u.regs.get .rsp - 48#64 + (-88#64) := by
    rw [Entrance.body]
    change u.regs.get .rsp - 248#64 + 112#64 = _
    bv_omega
  rw [stackMemory,atSlot,byteView_read64,byteView_read64,byteView_write64]
  exact StackSlots.other _ _ _ _ _ ((by decide +kernel :
    ∀ a : Fin 49, ∀ i : Fin 8, 8 ≤ (BitVec.ofNat 64 a.val + BitVec.ofNat 64 i.val - (-88#64)).toNat) offset)

theorem link (u : Cpu) : (stackMemory .cell u).readSize .q (u.regs.get .rsp) =
    u.mem.readSize .q (u.regs.get .rsp) := by
  have eq := above u ⟨48,by decide⟩
  simp only [BitVec.sub_add_cancel] at eq
  exact eq.trans (savedLink u)

#print axioms above
#print axioms link

theorem restored (h : NoValue v u s ∨ PublishedExit l v u s) : Restored u s := by
  rcases h with h | h
  all_goals
    refine ⟨h.top,?_,h.live,?_⟩
    · rw [h.ret,link]
    · intro i
      rw [h.saved,above u ⟨8 * (5 - i.val),by omega⟩,← frame_saved_memory .entry]
      exact frame_saved_word .entry u i

open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
variable {img : Crypto.Kzg.CellChallenge.X86_64.Image} {rom : Rom} {outer : BorrowScope}

theorem Journey.outcome {xs} (r : Journey img rom outer c l v u xs s)
    (d : Plan img rom outer c l v u) :
    Restored u s ∧ ∃ value, reference v = (s.regs.get .rax,value) ∧
      ∀ b, value = some b → (Crypto.BlsPairingCheck.X86_64.memory s).read64 l.result = if b then 1 else 0 := by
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
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Validation
