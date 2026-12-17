import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestChild
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86EncodePair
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

open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

structure Hashed (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (u : Cpu) : Prop where
  transcript : Transcript b q entries
  located : u.rip = CallSite.hash.link base
  status : statusWord u = 0
  dest : u.regs.get .r15 = b.request.base
  bytes : toLE 32 (readLimbs u.mem b.field.base).value = CellChallenge.referenceBytes q.commitments entries

namespace DigestArgs.Sent
variable (a : Sent r entries tick x y v) (m : DigestImage r image)
variable (df : x.cpu.flags.df = false)

theorem hashed {k : Nat}
    (run : HashEntry.Run (a.ready m df) (a.child m df k) es u) :
    Hashed base b q entries u := by
  have result := run.result
  have bytes := HashEntry.hash_bytes run
  have entry := a.admitted df m
  refine ⟨a.pending.input.toTranscript,result.returned.trans a.launch.link,
    result.success,(result.saved 5).trans (a.launch.saved5.trans a.pending.dest),?_⟩
  rw [← entry.data.resultPtr]
  exact bytes

#print axioms hashed
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
