import Proofs.Secp256k1Verify.ARMComputation

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Sign.ARM64 (storeWords store_public store_effect reduction reduction_public reduction_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)
open ECDH.ARM64 (Reads)
open Crypto.AES128CTR.ARM64 (PublicRegisters)

open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

def messageBuffer (s : State) : Region := ⟨s.readReg64 .x1,32⟩
def signatureBuffer (s : State) : Region := ⟨s.readReg64 .x2,64⟩
def resultBuffer (s : State) : Region := ⟨s.readReg64 .x3,8⟩

def message (s : State) := digestAt s.mem (s.readReg64 .x1)
def firstHalf (s : State) := digestAt s.mem (s.readReg64 .x2)
def secondHalf (s : State) := digestAt s.mem (s.readReg64 .x2 + 32#64)
def signature (s : State) : Vector UInt8 64 := firstHalf s ++ secondHalf s

def request (s : State) : Request :=
  ⟨s.readReg64 .x1,s.readReg64 .x2,digestValue (message s),digestValue (firstHalf s),digestValue (secondHalf s)⟩

def expected (s : State) := reference (initialKey s) (message s) (signature s)

theorem expected_eq (s : State) :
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

structure PublicCall (s t : State) : Prop where
  stack : s.sp = t.sp
  input : s.readReg64 .x0 = t.readReg64 .x0
  output : s.readReg64 .x3 = t.readReg64 .x3
  link : s.readReg64 .lr = t.readReg64 .lr
  key : initialKey s = initialKey t
  hash : message s = message t
  first : firstHalf s = firstHalf t
  second : secondHalf s = secondHalf t
  digest : s.readReg64 .x1 = t.readReg64 .x1
  sig : s.readReg64 .x2 = t.readReg64 .x2

theorem PublicCall.data {s t} (h : PublicCall s t) : request s = request t := by
  rw [request,request,h.digest,h.sig,h.hash,h.first,h.second]

theorem PublicCall.value {s t} (h : PublicCall s t) : expected s = expected t := by
  rw [expected_eq,expected_eq,h.key,h.data]

/-- Entry resources and linked image, including the literal table and the
    workspace after the fixed prologue has saved the caller's registers. -/
structure Invocation (base : BitVec 64) (s : State) : Prop extends DecodeStart base s where
  room : 1856 ≤ (s.sp).toNat ∧ (s.sp).toNat + 0 ≤ 2^64
  hash : Readable s.mem (messageBuffer s)
  sig : Readable s.mem (signatureBuffer s)
  outputArea : Writable s.mem (resultBuffer s)
  outputAligned : (s.readReg64 .x3).toNat % 8 = 0
  apartKey : (keyBuffer s).Disjoint (resultBuffer s)
  apartHash : (messageBuffer s).Disjoint (resultBuffer s)
  apartSig : (signatureBuffer s).Disjoint (resultBuffer s)
  hashFrame : (frame s).Disjoint (messageBuffer s)
  sigFrame : (frame s).Disjoint (signatureBuffer s)
  outFrame : (frame s).Disjoint (resultBuffer s)
  outWork : (work (localSP s) 928).Disjoint (resultBuffer s)
  context : ScalarContext base (localSP s) (base + 4792#64) (framed s)
  grants : Grants base (localSP s) (request s) (framed s).mem
  spillsClear : ClearRange (localSP s) 928 (s.sp - 96#64) 96
  spillsOut : ∀ j, j < 96 → 8 ≤ ((s.sp - 96#64) + BitVec.ofNat 64 j - s.readReg64 .x3).toNat
  writable : (framed s).mem.canWrite (s.readReg64 .x3) 8 = true

end Crypto.Secp256k1.Verify.ARM64
