import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestBudget
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (MemorySchedule)
open Crypto.RISCV64.SailPort

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.KzgValidateG1.RISCV64 (Event)

variable {base : Address} {s u v w : CPU} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}

open Crypto.Kzg.CellChallenge.RISCV64
open Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.HMACSHA256 (stackRegion_valid frame_base_end)
variable {image : Crypto.Kzg.CellChallenge.RISCV64.Image}

open EthLib.Base.ByteOrder (toLE)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

private theorem safe_append {sc : Crypto.Baseline.BorrowScope}
    (p : Iteration.Safe sc f) (q : Iteration.Safe sc g) : Iteration.Safe sc (f ++ g) :=
  fun e hit => (List.mem_append.mp hit).elim (p e) (q e)

inductive HashRun (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | done {y z : Point} {v : CPU} {es : Trace} {entries : Array CellChallenge.Entry}
      (a : DigestArgs.Sent r entries tick x y v) (m : DigestImage r image)
      (path : a.Wide m (tick + (DigestArgs.before base r.top b q).length) es z) :
      HashRun r image tick x ((DigestArgs.before base r.top b q) ++ record es) z

inductive WriteRun (r : Runtime base b q fixed)
    (tick : Nat) (x : Point) : Record → Point → Prop
  | done {u y z : Point} {v : CPU} {es : Trace} {entries : Array CellChallenge.Entry}
      (leg : Leg r tick x (record (StatusSite.hash.events base r.top 0)) u)
      (a : EncoderArgs.Sent r entries (tick + (record (StatusSite.hash.events base r.top 0)).length) u y v) (m : EncoderImage r)
      (path : a.Run m ((tick + (record (StatusSite.hash.events base r.top 0)).length) + (EncoderArgs.before base r.top).length) es z) :
      WriteRun r tick x ((record (StatusSite.hash.events base r.top 0)) ++ (EncoderArgs.before base r.top) ++ record es) z

theorem HashRun.safe (path : HashRun r image tick x f z) :
    Iteration.Safe (ownership b (stack r.start) fixed) f := by
  cases path with
  | done a m h => exact safe_append a.path.safe (Iteration.of_baseline h.allowed)

theorem WriteRun.safe (path : WriteRun r tick x f z) :
    Iteration.Safe (ownership b (stack r.start) fixed) f := by
  cases path with
  | done leg a m h => exact safe_append (safe_append leg.path.safe a.path.safe) (Iteration.of_baseline h.access)

noncomputable def successBudget (_image : Crypto.Kzg.CellChallenge.RISCV64.Image) (base sp : Address) (b : Buffers) (q : Request) : Nat :=
  (DigestArgs.before base sp b q).length + digestBudget q +
    ((record (StatusSite.hash.events base sp 0)).length + (EncoderArgs.before base sp).length + Crypto.Kzg.FrToBytes.RISCV64.stepBound)

structure Success (r : Runtime base b q fixed) (image : Crypto.Kzg.CellChallenge.RISCV64.Image)
    (tick : Nat) (x : Point) (f : Record) (z : Point) : Prop where
  path : ∃ g i y, HashRun r image tick x g y ∧ WriteRun r (tick + g.length) y i z ∧ f = g ++ i
  active : Active r z
  saved : Same x.cpu.mem z.cpu.mem (spill r.start)
  platform : Anchor x.cpu z.cpu
  site : Located base (.leave .success) z.cpu
  status : statusWord z.cpu = 0
  value : reference b.scratch.bytes q =
    (statusWord z.cpu,some (toLE 32 (readLimbs z.cpu.mem b.challenge).value))
  bound : f.length ≤ successBudget image base r.top b q

theorem Success.safe (h : Success r image tick x f z) :
    Iteration.Safe (ownership b (stack r.start) fixed) f := by
  obtain ⟨_,_,_,hash,write,rfl⟩ := h.path
  exact safe_append hash.safe write.safe

#print axioms HashRun.safe
#print axioms WriteRun.safe
#print axioms Success.safe
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
