import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestBudget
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

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private theorem safe_append {sc : Crypto.Baseline.BorrowScope}
    (p : Allowed sc f) (q : Allowed sc g) : Allowed sc (f ++ g) :=
  fun e hit => (List.mem_append.mp hit).elim (p e) (q e)

inductive HashRun (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.ARM64.Image) (fp : BitVec 32)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | done {y z : Point} {v : State} {es : Trace} {entries : Array CellChallenge.Entry}
      (a : DigestArgs.Sent r entries tick x y v) (m : DigestImage r image)
      (path : a.Wide m fp (tick + (DigestArgs.before base r.top b q).length) es z) :
      HashRun r image fp tick x ((DigestArgs.before base r.top b q) ++ record es) z

inductive WriteRun (r : Runtime base b q fixed) (fp : BitVec 32)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | done {u y z : Point} {v : State} {es : Trace} {entries : Array CellChallenge.Entry}
      (leg : Leg r tick x (record (StatusSite.hash.events base r.top 0)) u)
      (a : EncoderArgs.Sent r entries (tick + (record (StatusSite.hash.events base r.top 0)).length) u y v) (m : EncoderImage r)
      (path : a.Run m fp ((tick + (record (StatusSite.hash.events base r.top 0)).length) + (EncoderArgs.before base r.top).length) es z) :
      WriteRun r fp tick x ((record (StatusSite.hash.events base r.top 0)) ++ (EncoderArgs.before base r.top) ++ record es) z

variable {fp : BitVec 32}

theorem HashRun.safe (path : HashRun r image fp tick x f z) :
    Allowed (ownership b (stack r.start) fixed) f := by
  cases path with
  | done a m h => exact safe_append a.path.safe (h.allowed)

theorem WriteRun.safe (path : WriteRun r fp tick x f z) :
    Allowed (ownership b (stack r.start) fixed) f := by
  cases path with
  | done leg a m h => exact safe_append (safe_append leg.path.safe a.path.safe) (h.access)

noncomputable def successBudget (image : Crypto.Kzg.CellChallenge.ARM64.Image) (base sp : Address) (b : Buffers) (q : Request) : Nat :=
  (DigestArgs.before base sp b q).length + digestBudget image base sp b q +
    ((record (StatusSite.hash.events base sp 0)).length + (EncoderArgs.before base sp).length + 268)

structure Success (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.ARM64.Image) (fp : BitVec 32)
    (tick : Nat) (x : Point) (f : Record) (z : Point) : Prop where
  path : ∃ g i y, HashRun r image fp tick x g y ∧ WriteRun r fp (tick + g.length) y i z ∧ f = g ++ i
  active : Active r z
  saved : Same x.cpu.mem z.cpu.mem (spill r.start)
  platform : Anchor image x.cpu z.cpu
  site : Located base (.leave .success) z.cpu
  status : statusWord z.cpu = 0
  value : reference b.scratch.bytes q =
    (statusWord z.cpu,some (toLE 32 (readLimbs z.cpu.mem b.challenge).value))
  bound : f.length ≤ successBudget image base r.top b q

theorem Success.safe (h : Success r image fp tick x f z) :
    Allowed (ownership b (stack r.start) fixed) f := by
  obtain ⟨_,_,_,hash,write,rfl⟩ := h.path
  exact safe_append hash.safe write.safe

#print axioms HashRun.safe
#print axioms WriteRun.safe
#print axioms Success.safe
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
