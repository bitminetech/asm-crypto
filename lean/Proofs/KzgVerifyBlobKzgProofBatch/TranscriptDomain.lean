import Proofs.KzgVerifyBlobKzgProofBatch.TranscriptHeader

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot blobData Ready)
open Crypto.Kzg.CellChallenge (ByteSpan)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.ChaCha20 (readBytes)
open EthLib.Base.ByteOrder (toLE_ofLE)
open EthLib.Cryptography.Kzg (Bytes48 blsFieldToBytes)
open EthLib.Cryptography.Bls (Fr)
open Challenge (Row appendRow header header_size message transcript)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
def preamble (m : Arm64.Memory) (p : Address) :=
  ((m.write64 (p+24#64) domain0).write64 (p+32#64) domain1).write64 (p+40#64) elements

def fill (m : Arm64.Memory) (p n : Address) :=
  (preamble m p).write64 (p+48#64) (Arm64.rev64 n)

theorem initialized (m : Arm64.Memory) (p n : Address) :
    fill (writeWords m p (words n) 3) p n = init m p n := rfl

structure Constants (m : Arm64.Memory) (r : Region) (addr : Address) : Prop where
  low : m.read64 addr = domain0
  high : m.read64 (addr+8#64) = domain1
  outside : ∀ j : Fin 16, ¬r.Contains (addr + BitVec.ofNat 64 j.val)

variable {m : Arm64.Memory} {r : Region} {addr : Address} {cap n : Nat}

theorem Constants.preserved (h : Constants m r addr) (ready : Ready r cap n) (x : Address)
    (k : Nat) (small : k ≤ 7) :
    Constants (writeWords m (work r n).base (words x) k) r addr := by
  have fit : 8 + blobData n + 56 ≤ r.bytes := by have := ready.space;unfold blobData;omega
  have usable := ready.usable (blobData n) 56 (by unfold blobData;omega) fit
  have stable (i : Nat) (lt : i < 16) :=
    writeWords_outside m (work r n).base (words x) k (addr+BitVec.ofNat 64 i)
      (Nat.le_trans (by omega : 8*k ≤ 56) (caller_outside_delta _ usable.valid _
        (fun hit => h.outside ⟨i,lt⟩ (usable.inside _ hit))))
  refine ⟨(read64_eq_of_cells _ ?_).trans h.low,(read64_eq_of_cells _ ?_).trans h.high,h.outside⟩
  · intro j; exact stable j.val (by omega)
  · intro j
    rw [BitVec.add_assoc,← show BitVec.ofNat 64 8 = 8#64 from rfl,← BitVec.ofNat_add]
    exact stable _ (by omega)

theorem Constants.values (h : Constants m r addr) (ready : Ready r cap n) (x : Address) :
    let t := writeWords m (work r n).base (words x) 3
    t.read64 addr = domain0 ∧
      (t.write64 ((work r n).base+24#64) domain0).read64 (addr+8#64) = domain1 :=
  ⟨(h.preserved ready x 3 (by decide)).low,(h.preserved ready x 4 (by decide)).high⟩

#print axioms initialized
#print axioms Constants.preserved
#print axioms Constants.values
end Crypto.Kzg.VerifyBlobKzgProofBatch.Transcript
