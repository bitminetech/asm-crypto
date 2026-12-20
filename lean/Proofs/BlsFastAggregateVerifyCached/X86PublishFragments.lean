import Proofs.BlsFastAggregateVerifyCached.X86PublishEffect
import Proofs.BlsFastAggregateVerifyCached.X86Linked
import Proofs.BlsKeyCacheFill.X86CopyRights

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Publish

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

open Crypto.BlsKeyCacheFill (Word Buffers CopyAccess)
open Crypto.BlsKeyCacheFill.X86_64 (Steady src dst keyTested key_test copyWord keyMove key_move storeStatus tag_effect copy_prefix)
open Crypto.BlsFp12Conjugate (copyWords)


open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded Replay)
open Crypto.Poly1305.X86_64 (DataGrants localAccesses)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.P256.PointMul.X86_64 (observes)

theorem local_eq (s : Cpu) (i : Instr) :
    Crypto.BlsFpNeg.X86_64.localAccesses s i = localAccesses s i := by
  rcases i with ⟨op,width⟩
  unfold Crypto.BlsFpNeg.X86_64.localAccesses
  dsimp only
  split <;> rfl

theorem fixed_grants (a : Authority) (ops : List Instr) (s : Cpu) :
    Crypto.BlsG1Uncompress.X86_64.DataGrants a ops s = DataGrants a ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i ops ih => rw [Crypto.BlsG1Uncompress.X86_64.DataGrants,DataGrants,local_eq,ih]

theorem fixed_events {fast : Bool} {base : Val} {a : Authority} {s t : Cpu} {ops : List Instr}
    {e : List Event} (run : Replay decodeChunk (instructions fast) base a s ops e t) :
    e = parentTrace ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ observed _ _ ih =>
    rw [local_eq] at observed
    rw [parentTrace,observes_eq,observed,ih]
    rfl

theorem fragment_replay {fast : Bool} {base : Val} {a : Authority} {s : Cpu}
    {off : Nat} {ops : List Instr} (verified : checkFragment fast off ops = true)
    (pc : s.rip = base + BitVec.ofNat 64 off) (code : loaded (instructions fast) base s)
    (rights : CodeAuthority (instructions fast) base a) (data : DataGrants a ops s)
    (live : (execute ops s).ms = none) :
    LinkedReplay (profileWrapperFamily fast base) a s (parentTrace ops s) (execute ops s) := by
  obtain ⟨e,run⟩ := wrapper_replay_image verified pc code rights (by rw [fixed_grants];exact data) live
  rw [← fixed_events run]
  exact profile_wrapper_linked run

set_option maxHeartbeats 26000000 in
theorem fragments (fast : Bool) : checkFragment fast 557 copyKey = true ∧
    checkFragment fast 660 validEntry = true ∧ checkFragment fast 849 setInvalid = true := by
  cases fast <;> decide +kernel

#print axioms local_eq
#print axioms fixed_grants
#print axioms fixed_events
#print axioms fragment_replay
#print axioms fragments

end Crypto.BlsFastAggregateVerifyCached.X86_64.Publish
