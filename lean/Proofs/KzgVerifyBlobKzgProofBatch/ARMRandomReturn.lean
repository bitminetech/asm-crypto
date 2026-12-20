import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomDispatch
import Proofs.KzgVerifyBlobKzgProofBatch.RandomValue
import Proofs.ARM64.ImportedConfidentialCall

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash

open Crypto.Baseline (Region Address Authority)
open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.HMACSHA256.ARM64 (ShaResources establish_sha_entry ShaCallResult sha_actual_call)
open Arm64 (State)
open Crypto.ARM64.Imported

open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Transcript (Writes digest)
open Crypto.Kzg.BatchImages.Workspace (blobData)

def stackArea (fast : Bool) (s : State) : Region :=
  if fast then ⟨s.sp - 128#64,128⟩ else callerStack s

structure Returned (fast : Bool) (s u : State) : Prop where
  pc : u.pc = s.readReg64 .lr
  stack : u.sp = s.sp
  live : u.status = .Running
  saved : nonvolatile u = nonvolatile s
  frame : ∀ p, ¬(stackArea fast s).Contains p → ¬(callerOutput s).Contains p →
    u.mem.cells p = s.mem.cells p

variable {base : Address} {s u : State} {m : ByteList} {l : Log}
  {r : Region} {n : Nat} {auth : Authority} {fast : Bool}

theorem Run.returns (h : Run base m auth fast s u l) : Returned fast s u := by
  cases h with
  | scalar slow ran =>
    subst fast
    refine ⟨ran.returnAddress,ran.abi.stack,ran.running,ran.abi.nonvolatile,?_⟩
    obtain ⟨_,entry⟩ := ran.caller
    exact fun p stack data => ran.frame p (caller_outside_delta _ entry.stackValid p stack)
      (caller_outside_delta _ entry.outputValid p data)
  | hardware quick ran =>
    subst fast
    exact ⟨ran.result.pc,ran.result.stack,ran.result.live,ran.result.saved,
      fun p stack data => ran.result.frame p (caller_outside_delta _ ran.entry.memory.frameValid p stack)
        (caller_outside_delta _ ran.entry.memory.digestValid p data)⟩

theorem Returned.writes (h : Returned fast s u)
    (ptr : s.readReg64 .x1 = (digest r n).base)
    (sep : (stackArea fast s).Disjoint r) :
    Writes r (blobData n + (56 + 160*n)) 32 s.mem u.mem := by
  have eq : callerOutput s = digest r n :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ptr
  intro p hit out
  exact h.frame p (fun bad => sep p ⟨bad,hit⟩) (by rw [eq]; exact out)

#print axioms Run.returns
#print axioms Returned.writes
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.NativeHash
