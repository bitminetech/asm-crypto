import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestChild
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEncodePair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.ARM64
open Crypto.Kzg.CellChallenge.ARM64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.ARM64.Image}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure Hashed (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (u : State) : Prop where
  transcript : Transcript b q entries
  located : u.pc = CallSite.hash.link base
  status : statusWord u = 0
  dest : u.readReg64 .x24 = b.request.base
  result : u.readReg64 .x25 = b.challenge
  bytes : toLE 32 (readLimbs u.mem b.field.base).value = CellChallenge.referenceBytes q.commitments entries

namespace DigestArgs.Sent
variable (a : Sent r entries tick x y v) (m : DigestImage r image)

theorem hashed {k : Nat} {fp : BitVec 32}
    (run : HashEntry.Run (a.ready m) (a.child m k) fp es u) :
    Hashed base b q entries u := by
  have result := run.result
  have bytes := HashEntry.hash_bytes run
  have entry := a.admitted m
  refine ⟨a.pending.input.toTranscript,result.returned.trans a.launch.link,
    result.status,(congrFun result.abi.nonvolatile 6).trans (a.launch.saved5.trans a.pending.dest),
    (congrFun result.abi.nonvolatile 7).trans (a.launch.saved6.trans a.pending.result),?_⟩
  rw [← entry.data.resultPtr]
  exact bytes

#print axioms hashed
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
