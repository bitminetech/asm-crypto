import Proofs.Secp256k1Verify.X86Computation

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open ECDH.X86_64 (parentTrace observes DataGrants trace_append data_grants_append)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Sign.X86_64 (storeWords store_public store_effect reduction reduction_public reduction_effect Allowed store_grants reduction_grants)
open Crypto.Kzg.FrFromDigest (digestAt digestValue digest_words_value)

open Crypto.Baseline (Region)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)

def messageBuffer (s : Cpu) : Region := ⟨s.regs.get .rsi,32⟩
def signatureBuffer (s : Cpu) : Region := ⟨s.regs.get .rdx,64⟩
def resultBuffer (s : Cpu) : Region := ⟨s.regs.get .rcx,8⟩

def message (s : Cpu) := digestAt (byteView s.mem) (s.regs.get .rsi)
def firstHalf (s : Cpu) := digestAt (byteView s.mem) (s.regs.get .rdx)
def secondHalf (s : Cpu) := digestAt (byteView s.mem) (s.regs.get .rdx + 32#64)
def signature (s : Cpu) : Vector UInt8 64 := firstHalf s ++ secondHalf s

def request (s : Cpu) : Request :=
  ⟨s.regs.get .rsi,s.regs.get .rdx,digestValue (message s),digestValue (firstHalf s),digestValue (secondHalf s)⟩

def expected (s : Cpu) := reference (initialKey s) (message s) (signature s)

theorem expected_eq (s : Cpu) :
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

structure PublicCall (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  output : s.regs.get .rcx = t.regs.get .rcx
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)
  key : initialKey s = initialKey t
  hash : message s = message t
  first : firstHalf s = firstHalf t
  second : secondHalf s = secondHalf t
  digest : s.regs.get .rsi = t.regs.get .rsi
  sig : s.regs.get .rdx = t.regs.get .rdx

theorem PublicCall.data {s t} (h : PublicCall s t) : request s = request t := by
  rw [request,request,h.digest,h.sig,h.hash,h.first,h.second]

theorem PublicCall.value {s t} (h : PublicCall s t) : expected s = expected t := by
  rw [expected_eq,expected_eq,h.key,h.data]

/-- Entry resources and linked image, including the literal table and the
    workspace after the fixed prologue has saved the caller's registers. -/
structure Invocation (base : BitVec 64) (a : Authority) (s : Cpu) : Prop extends DecodeStart base a s where
  room : 1808 ≤ (s.regs.get .rsp).toNat ∧ (s.regs.get .rsp).toNat + 8 ≤ 2^64
  hash : Readable a (messageBuffer s)
  sig : Readable a (signatureBuffer s)
  outputArea : Writable a (resultBuffer s)
  outputAligned : (s.regs.get .rcx).toNat % 8 = 0
  apartKey : (keyBuffer s).Disjoint (resultBuffer s)
  apartHash : (messageBuffer s).Disjoint (resultBuffer s)
  apartSig : (signatureBuffer s).Disjoint (resultBuffer s)
  hashFrame : (frame s).Disjoint (messageBuffer s)
  sigFrame : (frame s).Disjoint (signatureBuffer s)
  outFrame : (frame s).Disjoint (resultBuffer s)
  outWork : (work (localSP s) 920).Disjoint (resultBuffer s)
  context : ScalarContext base a (localSP s) (base + 6192#64) (framed s)
  grants : Grants base a (localSP s) (request s) (byteView (framed s).mem)
  spillsClear : ClearRange (localSP s) 920 (spills s).base 56
  spillsOut : ∀ j, j < 56 → 8 ≤ ((spills s).base + BitVec.ofNat 64 j - s.regs.get .rcx).toNat
  writable : DataPermitted a ⟨true,s.regs.get .rcx,8⟩
  invalidTarget : canonical (base + 1115#64) = true

end Crypto.Secp256k1.Verify.X86_64
