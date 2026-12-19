import Proofs.BlsFastVerify.Trail
import Proofs.BlsG1Uncompress.ARMBytes

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1800000

namespace Crypto.BlsFastVerify

open Crypto.Baseline (Address Region)
open Crypto.BlsAggregateKeys (Keys)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsMillerLoop (Stack Within Unchanged)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsCoreVerify (wire publicKey)
open Crypto.BlsG1Double (pointValue coordinates readPoint)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsVerify (Nested)

variable {l : Layout} {k j : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n u o : Arm64.Memory} {ks : Keys} {code : Address}

structure Aggregated (ks : Keys) (k : Stack) (n : Arm64.Memory) (code : Address) : Prop where
  status : code = BlsAggregateKeys.status ks
  value : ∀ p, BlsAggregateKeys.reference ks = .ok p → pointValue n k.body = coordinates p

structure Ready (ks : Keys) (k : Stack) (n : Arm64.Memory) : Prop where
  valid : BlsG1Neg.Valid (readPoint n k.body)
  agrees : ∀ msg sig, verdict ks msg sig =
    BlsCoreVerify.verdict (BlsG1Compress.reference (readPoint n k.body)) msg sig

theorem Aggregated.ready (a : Aggregated ks k n code) (ok : code = 0) : Ready ks k n := by
  obtain ⟨p,h⟩ := accepted ks (a.status.symm.trans ok)
  obtain ⟨valid,agrees⟩ := compress_point h (a.value p h)
  exact ⟨valid,agrees⟩

def Encoded (k : Stack) (n u : Arm64.Memory) :=
  (readWords u (encoded k).base).bytes = BlsG1Compress.reference (readPoint n k.body)

def Answer (l : Layout) (k : Stack) (m o : Arm64.Memory) :=
  o.read64 l.valid = verdict (l.keys.keys m) l.msg (wire (l.core k) m)

theorem Aggregated.failure (a : Aggregated (l.keys.keys m) k n code)
    (bad : code ≠ 0) (zero : n.read64 l.valid = 0) : Answer l k m n := by
  unfold Answer
  rw [rejected _ _ _ (fun e => bad (a.status.trans e)),zero]
  rfl

theorem Ready.success (a : Ready (l.keys.keys m) k n) (wrote : Encoded k n u)
    (v : Space l k msg dst) (e : Effect l k m u)
    (r : BlsCoreVerify.Result (l.core k) (publicKey (l.core k) u) (wire (l.core k) u) o) :
    Answer l k m o := by
  have key : publicKey (l.core k) u = BlsG1Compress.reference (readPoint n k.body) :=
    (BlsG1Uncompress.ARM64.read_word_bytes u (encoded k).base).symm.trans wrote
  unfold Answer
  rw [a.agrees,← key,← v.wire_eq e]
  exact r

theorem Aggregated.initial (v : Space l k msg dst) (e : Effect l k m u)
    (a : Aggregated (l.keys.keys u) k n code) : Aggregated (l.keys.keys m) k n code := by
  rw [← v.keys_eq e]
  exact a

#print axioms Aggregated.ready
#print axioms Aggregated.failure
#print axioms Ready.success
#print axioms Aggregated.initial

end Crypto.BlsFastVerify
