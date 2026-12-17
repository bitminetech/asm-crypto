import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVDigestPlacement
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

open Crypto.Kzg.ComputeChallenge.RISCV64 (nested)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)
structure Hashed (base : Address) (b : Buffers) (q : Request) (entries : Array CellChallenge.Entry)
    (u : CPU) : Prop where
  transcript : Transcript b q entries
  located : u.pc = CallSite.hash.link base
  status : statusWord u = 0
  dest : u.reg 22#5 = b.request.base
  result : u.reg 23#5 = b.challenge
  bytes : toLE 32 (readLimbs u.mem b.field.base).value = CellChallenge.referenceBytes q.commitments entries
open Crypto.Kzg.ComputeCells.RISCV64 (Readable)

namespace DigestArgs.Sent

structure Wide (a : Sent r entries tick x y v) (m : DigestImage r image)
    (k : Nat) (es : Trace) (z : Point) : Prop where
  path : (a.ambient m k).Execution es (z.cpu,z.machine)
  bound : es.length ≤ 15 + instructionBound (a.ready m).args
  result : (a.ambient m k).Result (z.cpu,z.machine)
  allowed : Allowed (ownership b (stack r.start) fixed) es

variable (a : Sent r entries tick x y v) (m : DigestImage r image)

theorem wide_pair {kb : Nat} (other : Sent d entries kb z t w) (ri : DigestImage d image)
    (level : r.top = d.top) (la lb : Nat) :
    ∃ es u o, a.Wide m la es u ∧ other.Wide ri lb es o := by
  have eq : r.start.reg 2#5 = d.start.reg 2#5 := by unfold Runtime.top at level;bv_omega
  have level' : y.cpu.reg 2#5 = t.cpu.reg 2#5 := by rw [a.launch.frame.level,other.launch.frame.level,eq]
  have same := (a.admitted m).same (other.admitted ri) level'
    (a.launch.link.trans other.launch.link.symm)
  have publicData : Crypto.Kzg.CellChallenge.RISCV64.Qualified.Public (a.ready m).toEntry (other.ready ri).toEntry := by
    exact ⟨same.result,same.request,same.scratch,same.extent,same.stack,same.link,
      same.commitments,same.entries,same.table,same.commitmentIndices,same.cellIndices,same.cells,
      same.proofs,same.pointers⟩
  obtain ⟨outA,first,trA,pathA,boundA,resA,accessA⟩ :=
    (a.ambient m la).execute
  obtain ⟨outB,second,trB,pathB,boundB,resB,accessB⟩ :=
    (other.ambient ri lb).execute
  have equalTrace := Crypto.Kzg.CellChallenge.RISCV64.trace_public (Crypto.Kzg.CellChallenge.RISCV64.Qualified.Public.enough publicData) trA trB
  have head : (a.ready m).head = (other.ready ri).head := publicData.head
  rw [← equalTrace,← head] at pathB boundB accessB
  exact ⟨(a.ready m).head ++ first,⟨outA.1,outA.2⟩,⟨outB.1,outB.2⟩,
    ⟨pathA,boundA,resA,accessA⟩,⟨pathB,boundB,resB,accessB⟩⟩

theorem completed {k : Nat}
    (h : a.Wide m k es z) : Hashed base b q entries z.cpu := by
  have result := h.result.value
  have entry := a.admitted m

  refine ⟨a.pending.input.toTranscript,result.pc.trans a.launch.link,result.success,
    (result.saved 7).trans (a.launch.saved5.trans a.pending.dest),
    (result.saved 8).trans (a.launch.saved6.trans a.pending.result),?_⟩
  rw [← entry.data.resultPtr,CellChallenge.ethLib_bytes]
  have val := result.value
  simp only [view_mem,readLimbs,restricted_read64] at val
  exact val

#print axioms wide_pair
#print axioms completed
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
