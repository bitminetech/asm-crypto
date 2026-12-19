import Proofs.BlsFastVerify.Child
import Proofs.BlsG1Add.ARMStandardSelectorComplete

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1400000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastVerify

open Crypto.BlsAggregateKeys (Keys)
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open Crypto.BlsCoreVerify (publicKey wire)
open EthLib.Cryptography.Bls (G1)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

variable {l : Layout} {k : Stack} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {m n u t : Arm64.Memory} {ks : Keys} {code : BitVec 64}

def CanonicalKey (l : Layout) (k : Stack) (ks : Keys) (m : Arm64.Memory) :=
  ∃ sum, BlsAggregateKeys.reference ks = .ok sum ∧ publicKey (l.core k) m = G1.compress sum

theorem CanonicalKey.same (h : CanonicalKey l k ks m) (g : CanonicalKey l k ks n) :
    publicKey (l.core k) m = publicKey (l.core k) n := by
  obtain ⟨p,hp,key⟩ := h
  obtain ⟨q,hq,key'⟩ := g
  have eq : p = q := Except.ok.inj (hp.symm.trans hq)
  rw [key,key',eq]

theorem CanonicalKey.verdict_eq (h : CanonicalKey l k ks m) (sig : BlsG2Uncompress.Input) :
    verdict ks l.msg sig = BlsCoreVerify.verdict (publicKey (l.core k) m) l.msg sig := by
  obtain ⟨p,hp,key⟩ := h
  unfold BlsAggregateKeys.reference at hp
  unfold verdict reference EthLib.Cryptography.Bls.Signatures.fastAggregateVerify
  rw [hp,key]
  rfl

theorem CanonicalKey.keep (h : CanonicalKey l k ks m) (v : Space l k msg dst)
    (same : Unchanged m n k.localFrame) : CanonicalKey l k ks n := by
  obtain ⟨p,hp,key⟩ := h
  refine ⟨p,hp,Eq.trans ?_ key⟩
  apply Vector.ext
  intro i hi
  simp only [publicKey,BlsG1Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (same _
    (v.encoded_local _ (caller_region_contains_offset _ v.encoded_valid i hi))))

theorem Aggregated.transfer (h : Aggregated ks k m code) (v : Space l k msg dst)
    (same : Unchanged m n k.localFrame) : Aggregated ks k n code := by
  refine ⟨h.status,fun p e => ?_⟩
  exact (BlsG1Add.Standard.ARM64.point_agrees n m k.body v.point_valid
    (fun q hit => same q (v.temps_local q (point_inside k q hit)))).trans (h.value p e)

theorem Aggregated.encode (h : Aggregated ks k n code) (ok : code = 0)
    (wrote : Encoded k n u) : CanonicalKey l k ks u := by
  obtain ⟨p,e⟩ := accepted ks (h.status.symm.trans ok)
  obtain ⟨_,eq⟩ := BlsG1Mul.decoded_point (h.value p e)
  refine ⟨p,e,?_⟩
  have key : publicKey (l.core k) u = BlsG1Compress.reference (readPoint n k.body) :=
    (BlsG1Uncompress.ARM64.read_word_bytes u (encoded k).base).symm.trans wrote
  rw [key]
  change G1.compress (decode (readPoint n k.body)) = _
  rw [eq]

theorem CanonicalKey.answer (h : CanonicalKey l k (l.keys.keys m) n)
    (v : Space l k msg dst) (e : Effect l k m n)
    (r : BlsCoreVerify.Result (l.core k) (publicKey (l.core k) n) (wire (l.core k) n) u) :
    Answer l k m u := by
  unfold Answer
  rw [h.verdict_eq,← v.wire_eq e]
  exact r

#print axioms CanonicalKey.same
#print axioms CanonicalKey.verdict_eq
#print axioms CanonicalKey.keep
#print axioms Aggregated.transfer
#print axioms Aggregated.encode
#print axioms CanonicalKey.answer

end Crypto.BlsFastVerify
