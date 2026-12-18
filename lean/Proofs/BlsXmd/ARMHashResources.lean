import Proofs.BlsXmd.ARMAccelerated
import Proofs.BlsXmd.ARMPacket
import Proofs.HMACSHA256.ARM64ShaEntry
import Proofs.HMACSHA256.RegionSlice

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 320000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList stackRegion stackRegion_slice regionSlice
  regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (ShaResources establish_sha_entry)

/-- Common resources of the linked portable and SHA2 calls. The full portable
    frame also contains the smaller SHA2 frame. -/
def hashText (fast : Bool) (base : Address) : Region :=
  ⟨base,if fast then 960 else 896⟩

def hashCode (fast : Bool) (base : Address) :=
  if fast then Crypto.ARM64.SHA.program base else Crypto.ARM64.Imported.program base

structure HashReady (sc : BorrowScope) (fast : Bool) (base : Address) (s : CPU)
    (a : ByteArray) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  loaded : (hashCode fast base).CodeLoaded s.mem
  length : a.size < 2^61
  encoded : EncodedByteList s.mem (s.readReg64 .x0) (packet a)
  msgAligned : (s.readReg64 .x0).toNat % 8 = 0
  outAligned : (s.readReg64 .x1).toNat % 8 = 0
  aligned : s.sp.toNat % 16 = 0
  available : 416 ≤ s.sp.toNat
  input : (callerInput s (packet a).size).Valid
  output : (callerOutput s).Valid
  stack : (callerStack s).Valid
  code : (hashText fast base).Valid
  oi : (callerOutput s).Disjoint (callerInput s (packet a).size)
  os : (callerOutput s).Disjoint (callerStack s)
  oc : (callerOutput s).Disjoint (hashText fast base)
  si : (callerStack s).Disjoint (callerInput s (packet a).size)
  st : (callerStack s).Disjoint (hashText fast base)
  textHeld : ∀ p, (hashText fast base).Contains p → sc.shared p
  inHeld : ∀ p, (callerInput s (packet a).size).Contains p → sc.exclusive p
  outHeld : ∀ p, (callerOutput s).Contains p → sc.exclusive p
  stackHeld : ∀ p, (callerStack s).Contains p → sc.exclusive p
  read : ∀ p, sc.protected p → s.mem.canRead p 1 = true
  write : ∀ p, sc.exclusive p → s.mem.canWrite p 1 = true

variable {sc : BorrowScope} {base : Address} {s : CPU} {a : ByteArray} {fast : Bool}

theorem HashReady.size (r : HashReady sc fast base s a) : (packet a).size < 2^64 := by
  have length := r.length
  change 24+a.size < 2^64
  omega

theorem HashReady.scalar (r : HashReady sc false base s a) :
    CallerEntry base s (packet a) (packet a).size := by
  have loaded : (Crypto.ARM64.Imported.program base).CodeLoaded s.mem := by
    simpa only [hashCode,Bool.false_eq_true,if_false] using r.loaded
  have res : ShaResources base s (packet a).size :=
    ⟨loaded,r.msgAligned,r.outAligned,r.aligned,r.available,r.input,r.output,r.stack,
     r.code,r.oi,r.os,r.oc,r.si,r.st,fun p h => r.read p (.inr (r.inHeld p h)),
     fun p h => r.read p (.inr (r.stackHeld p h)),fun p h => r.write p (r.stackHeld p h),
     fun p h => r.write p (r.outHeld p h)⟩
  exact establish_sha_entry (packet_valid a) (Nat.le_refl _) r.size r.length r.encoded res r.pc r.live

theorem vector_bytes (m : Arm64.Memory) (p : Address) (v : Vector UInt8 32)
    (digest : memoryBytes32 m p = v.map UInt8.toBitVec) : Holds m p (ByteArray.mk v.toArray) := by
  intro i
  have h : i.val < 32 := by simpa using i.isLt
  have b := congrArg (fun x : Vector (BitVec 8) 32 => x[i.val]) digest
  simpa [memoryBytes32,addr] using b

theorem scalar_digest {out : CPU} {ev : List InstructionObservation}
    (result : Crypto.HMACSHA256.ARM64.ShaCallResult base s out (packet a) ev)
    (length : a.size < 2^61) :
    Holds out.mem (s.readReg64 .x1) (EthLib.Cryptography.Hash.Sha256.hash a) := by
  rw [← digest_eq a length]
  have d := result.digest
  change memoryBytes32 out.mem (s.readReg64 .x1) = (Crypto.Reference.digest a).map UInt8.toBitVec at d
  exact vector_bytes out.mem (s.readReg64 .x1) (Crypto.Reference.digest a) d

#print axioms HashReady.size
#print axioms HashReady.scalar
#print axioms vector_bytes
#print axioms scalar_digest

end Crypto.BlsXmd.ARM64
