import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEncoderReturn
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

structure Anchor (image : Crypto.Kzg.CellChallenge.ARM64.Image) (s u : State) : Prop where
  x18 : u.readReg64 .x18 = s.readReg64 .x18
  vectors : Crypto.ARM64.SHA.PreservedVectors s u
  scalar : image.fast = false → u.vregs = s.vregs
  fpsr : u.fpsr = s.fpsr
  tls : u.tpidrEl0 = s.tpidrEl0

theorem Anchor.trans (a : Anchor image s u) (d : Anchor image u v) : Anchor image s v :=
  ⟨d.x18.trans a.x18,d.vectors.trans a.vectors,fun slow => (d.scalar slow).trans (a.scalar slow),
    d.fpsr.trans a.fpsr,d.tls.trans a.tls⟩

theorem Anchor.of_fixed (image : Crypto.Kzg.CellChallenge.ARM64.Image) (a : FixedCPU s u) :
    Anchor image s u :=
  ⟨a.x18,vector_registers a.vectors,fun _ => a.vectors,a.fpsr,a.tls⟩

noncomputable def digestBudget (image : Crypto.Kzg.CellChallenge.ARM64.Image)
    (base sp : Address) (b : Buffers) (q : Request) : Nat :=
  let p := CallSite.hash.target base + 64#64
  let work := (b.work q.m q.n).base + 8#64
  let len := 48 + 48 * q.m + 2112 * q.n
  let sha := if image.fast then
    Accelerated.budget (shaBase image p) (sp - 96#64) work
      (CellChallenge.digest work q.m q.n).base (p + 308#64) len
    else 512 + 4000 * ((len + 8) / 64 + 1)
  21 + (30 + 13 * q.m + 536 * q.n + 3 + sha + 3 + 247 + 7)

namespace DigestArgs.Sent
variable {a : Sent r entries tick x y v} {m : DigestImage r image} {fp : BitVec 32}
    {k : Nat} (h : a.Wide m fp k es z)

include h
theorem Wide.anchor : Anchor image x.cpu z.cpu := by
  apply (Anchor.of_fixed image a.held.platform).trans
  have abi := h.result.abi
  exact ⟨congrFun abi.nonvolatile 0,abi.vectors,abi.scalar,abi.fpsr,abi.threadPointer⟩

theorem Wide.budget : (record es).length ≤ digestBudget image base r.top b q := by
  rw [Iteration.record_length]
  refine h.bound.trans (le_of_eq ?_)
  have count : (a.ready m).args.entries.size = q.n := a.pending.input.size
  have commits : (a.ready m).args.commitments.size = q.m := rfl
  have len : (a.ready m).args.sha.bytes.size = 48 + 48 * q.m + 2112 * q.n := by
    rw [CellChallenge.Inputs.sha,CellChallenge.message_size,count,commits]

  have stack : (a.ready m).body.cpu.sp = r.top := a.launch.frame.level
  have ptr : (a.ready m).body.cpu.readReg64 .x2 = (b.work q.m q.n).base + 8#64 :=
    (a.ready m).regs.2.2.1.trans (congrArg (· + 8#64) (a.admitted m).data.scratchPtr)
  unfold Enough.bound instructionBound hashBound CellChallenge.Inputs.digest
  rw [len,count,commits,stack,ptr]
  rfl

#print axioms Wide.anchor
#print axioms Wide.budget
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
