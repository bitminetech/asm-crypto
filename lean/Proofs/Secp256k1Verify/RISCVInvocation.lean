import Proofs.Secp256k1Verify.RISCVComputation

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)
open Sign.RISCV64 (storeWords store_public store_effect reduction reduction_public reduction_effect Readable store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Writable)

def messageBuffer (s : CPU) : Region := ⟨s.reg 11,32⟩
def signatureBuffer (s : CPU) : Region := ⟨s.reg 12,64⟩
def resultBuffer (s : CPU) : Region := ⟨s.reg 13,8⟩

def message (s : CPU) := digestAt s.mem (s.reg 11)
def firstHalf (s : CPU) := digestAt s.mem (s.reg 12)
def secondHalf (s : CPU) := digestAt s.mem (s.reg 12 + 32#64)
def signature (s : CPU) : Vector UInt8 64 := firstHalf s ++ secondHalf s

def request (s : CPU) : Request :=
  ⟨s.reg 11,s.reg 12,digestValue (message s),digestValue (firstHalf s),digestValue (secondHalf s)⟩

def expected (s : CPU) := reference (initialKey s) (message s) (signature s)

theorem expected_eq (s : CPU) :
    expected s = (LiftX.lift (initialKey s)).map
      (fun q => check q (request s).e (request s).r (request s).z) := by
  rw [expected,← calls_eq_reference,calls]
  have fst : (signature s).toList.take 32 = (firstHalf s).toList := by
    rw [signature,Vector.toList_append]
    exact List.take_left' (by simp)
  have snd : (signature s).toList.drop 32 = (secondHalf s).toList := by
    rw [signature,Vector.toList_append]
    exact List.drop_left' (by simp)
  simp only [fst,snd]
  rfl

structure PublicCall (s t : CPU) : Prop where
  stack : s.reg 2 = t.reg 2
  input : s.reg 10 = t.reg 10
  output : s.reg 13 = t.reg 13
  link : s.reg 1 = t.reg 1
  key : initialKey s = initialKey t
  hash : message s = message t
  first : firstHalf s = firstHalf t
  second : secondHalf s = secondHalf t
  digest : s.reg 11 = t.reg 11
  sig : s.reg 12 = t.reg 12

theorem PublicCall.data {s t} (h : PublicCall s t) : request s = request t := by
  rw [request,request,h.digest,h.sig,h.hash,h.first,h.second]

theorem PublicCall.value {s t} (h : PublicCall s t) : expected s = expected t := by
  rw [expected_eq,expected_eq,h.key,h.data]

/-- Entry resources and linked image, including the literal table and the
    workspace after the fixed prologue has saved the caller's registers. -/
structure Invocation (base : BitVec 64) (s : CPU) : Prop extends DecodeStart base s where
  room : 1936 ≤ (s.reg 2).toNat ∧ (s.reg 2).toNat + 0 ≤ 2^64
  hash : Crypto.P256.PointLoad.ARM64.Readable s.mem (messageBuffer s)
  sig : Crypto.P256.PointLoad.ARM64.Readable s.mem (signatureBuffer s)
  outputArea : Writable s.mem (resultBuffer s)
  outputAligned : (s.reg 13).toNat % 8 = 0
  apartKey : (keyBuffer s).Disjoint (resultBuffer s)
  apartHash : (messageBuffer s).Disjoint (resultBuffer s)
  apartSig : (signatureBuffer s).Disjoint (resultBuffer s)
  hashFrame : (frame s).Disjoint (messageBuffer s)
  sigFrame : (frame s).Disjoint (signatureBuffer s)
  outFrame : (frame s).Disjoint (resultBuffer s)
  outWork : (work (localSP s) 992).Disjoint (resultBuffer s)
  context : ScalarContext base (localSP s) (base + 6176#64) (framed s)
  grants : Grants base (localSP s) (request s) (framed s).mem
  spillsClear : ClearRange (localSP s) 992 (s.reg 2 - 112#64) 104
  spillsOut : ∀ j, j < 104 → 8 ≤ ((s.reg 2 - 112#64) + BitVec.ofNat 64 j - s.reg 13).toNat
  writable : (Access.write (s.reg 13) .double).permitted (framed s).mem = true

end Crypto.Secp256k1.Verify.RISCV64
