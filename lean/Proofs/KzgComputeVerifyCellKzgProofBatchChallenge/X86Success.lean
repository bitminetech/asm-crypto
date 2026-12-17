import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestBudget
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

private theorem safe_append {sc : Crypto.Baseline.BorrowScope}
    (p : Allowed sc f) (q : Allowed sc g) : Allowed sc (f ++ g) :=
  fun e hit => (List.mem_append.mp hit).elim (p e) (q e)

inductive HashRun (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | done {y z : Point} {v : Cpu} {es : Trace} {entries : Array CellChallenge.Entry}
      (a : DigestArgs.Sent r entries tick x y v) (m : DigestImage r image) (df : x.cpu.flags.df = false)
      (path : a.Wide m df (tick + (DigestArgs.before base r.top b q).length) es z) :
      HashRun r image tick x ((DigestArgs.before base r.top b q) ++ record es) z

inductive WriteRun (r : Runtime base b q fixed adx auth)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | done {u y z : Point} {v : Cpu} {es : Trace} {entries : Array CellChallenge.Entry}
      (leg : Leg r tick x (record (StatusSite.hash.events base r.top 0)) u)
      (a : EncoderArgs.Sent r entries (tick + (record (StatusSite.hash.events base r.top 0)).length) u y v) (m : EncoderImage r)
      (path : a.Run m ((tick + (record (StatusSite.hash.events base r.top 0)).length) + (EncoderArgs.before base r.top).length) es z) :
      WriteRun r tick x ((record (StatusSite.hash.events base r.top 0)) ++ (EncoderArgs.before base r.top) ++ record es) z

theorem HashRun.safe (path : HashRun r image tick x f z) :
    Allowed (ownership b (stack r.start) fixed) f := by
  cases path with
  | done a m df h => exact safe_append a.path.safe (h.allowed)

theorem WriteRun.safe (path : WriteRun r tick x f z) :
    Allowed (ownership b (stack r.start) fixed) f := by
  cases path with
  | done leg a m h => exact safe_append (safe_append leg.path.safe a.path.safe) (h.access)

noncomputable def successBudget (image : Crypto.Kzg.CellChallenge.X86_64.Image) (base sp : Address) (b : Buffers) (q : Request) : Nat :=
  (DigestArgs.before base sp b q).length + digestBudget image q +
    ((record (StatusSite.hash.events base sp 0)).length + (EncoderArgs.before base sp).length + Crypto.Kzg.FrToBytes.X86_64.stepBound)

structure Success (r : Runtime base b q fixed adx auth) (image : Crypto.Kzg.CellChallenge.X86_64.Image)
    (tick : Nat) (x : Point) (f : Record) (z : Point) : Prop where
  path : ∃ g i y, HashRun r image tick x g y ∧ WriteRun r (tick + g.length) y i z ∧ f = g ++ i
  active : Active r z
  saved : Same (byteView x.cpu.mem) (byteView z.cpu.mem) (spill r.start)
  platform : Anchor image x.cpu z.cpu
  site : Located base (.leave .success) z.cpu
  status : statusWord z.cpu = 0
  value : reference b.scratch.bytes q =
    (statusWord z.cpu,some (toLE 32 (readLimbs z.cpu.mem b.challenge).value))
  bound : f.length ≤ successBudget image base r.top b q

theorem Success.safe (h : Success r image tick x f z) :
    Allowed (ownership b (stack r.start) fixed) f := by
  obtain ⟨_,_,_,hash,write,rfl⟩ := h.path
  exact safe_append hash.safe write.safe

#print axioms HashRun.safe
#print axioms WriteRun.safe
#print axioms Success.safe
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
