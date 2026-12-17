import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EncoderReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.X86_64
open Crypto.Kzg.CellChallenge.X86_64.Guard
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.X86_64.Image}

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.X86_64 (readLimbs)

def Anchor (image : Crypto.Kzg.CellChallenge.X86_64.Image) (s u : Cpu) :=
  profilePlatform image u = profilePlatform image s

theorem Anchor.trans (a : Anchor image s u) (d : Anchor image u v) : Anchor image s v :=
  Eq.trans d a

theorem Anchor.of_fixed (image : Crypto.Kzg.CellChallenge.X86_64.Image) (a : platformState u = platformState s) :
    Anchor image s u := profile_platform image a

def digestBudget (image : Crypto.Kzg.CellChallenge.X86_64.Image) (q : Request) : Nat :=
  13 + (45 + q.m * 56 + q.n * 2118 + 4 + hashSteps image (48 + 48 * q.m + 2112 * q.n) +
    3 + Crypto.Kzg.FrFromDigest.X86_64.stepBound + 8)

namespace DigestArgs.Sent
variable {a : Sent r entries tick x y v} {m : DigestImage r image} {df : x.cpu.flags.df = false}
    {k : Nat} (h : a.Wide m df k es z)

include h
theorem Wide.anchor : Anchor image x.cpu z.cpu := by
  apply (Anchor.of_fixed image a.held.platform).trans
  exact h.result.platform

theorem Wide.budget : (record es).length ≤ digestBudget image q := by
  rw [Iteration.record_length]
  refine h.bound.trans (le_of_eq ?_)
  have count : (a.ready m df).args.entries.size = q.n := a.pending.input.size
  have commits : (a.ready m df).args.commitments.size = q.m := rfl
  have len : (a.ready m df).args.sha.bytes.size = 48 + 48 * q.m + 2112 * q.n := by
    rw [CellChallenge.Inputs.sha,CellChallenge.message_size,count,commits]
  unfold Crypto.Kzg.CellChallenge.X86_64.stepBound
  rw [len,count,commits]
  rfl

#print axioms Wide.anchor
#print axioms Wide.budget
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
