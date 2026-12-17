import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEncoderCall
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

open Crypto.Kzg.FrToBytes.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.ComputeCells.ARM64 (Holds linked_readable linked_permissions)

namespace EncoderArgs.Sent

variable {a : Sent r entries tick x y v} {m : EncoderImage r} {fp : BitVec 32}
    {k : Nat} (h : a.Run m fp k es z)
include h

theorem carried : Carried b (stack r.start) fixed y.cpu z.cpu := by
  constructor
  · intro p shared
    apply h.kept p (.inl shared)
    exact fun own => r.entry.regions.apart p shared ((a.admitted m).delegate.exclusive p own)
  · intro rights
    have held (p : Address) (hit : (ownership b (stack r.start) fixed).protected p) : Holds r.env p :=
      fun i u => (r.env.cells i u trivial p hit).symm
    refine ⟨fun p hit => linked_readable h.path (held p hit) (rights.read p hit),?_⟩
    intro p hit
    have same := linked_permissions h.path (held p (.inr hit))
    simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,same] using rights.write p hit

theorem saved : Same x.cpu.mem z.cpu.mem (spill r.start) := by
  apply a.held.spills.trans
  intro p hit
  have inside := r.entry.spill_inside p hit
  apply h.kept p (.inr (.inl inside))
  rintro (st|out)
  · exact a.launch.frame.separate 256 (by decide) p ⟨st,hit⟩
  · change (outputRegion y.cpu).Contains p at out
    rw [(a.admitted m).dest_area] at out
    exact r.entry.regions.stackOutput p ⟨inside,out⟩

theorem active : Active r z := by
  exact ⟨⟨a.incoming.carried.trans (carried h),h.result.running⟩,
    h.result.abi.stack.trans a.launch.frame.level⟩

theorem platform : FixedCPU x.cpu z.cpu := by
  have abi := h.result.abi
  exact a.held.platform.trans ⟨congrFun abi.nonvolatile 0,abi.vectors,abi.fpsr,abi.threadPointer⟩

theorem success : Located base (.leave .success) z.cpu ∧ statusWord z.cpu = 0 :=
  ⟨h.result.returns.trans a.launch.link,h.result.returnStatus⟩

#print axioms saved
#print axioms active
#print axioms platform
#print axioms success
end EncoderArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
