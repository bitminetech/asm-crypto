import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestConnect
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

open Crypto.Kzg.ComputeChallenge.ARM64 (nested)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Kzg.ComputeCells.ARM64 (Readable)

namespace DigestArgs.Sent

def outerEnv (r : Runtime base b q fixed) (k : Nat) :
    BorrowEnvironment (ownership b (stack r.start) fixed) (fun _ => True) :=
  nested r.env k ⟨fun _ h => .inl h,fun _ h => h⟩

structure Wide (a : Sent r entries tick x y v) (m : DigestImage r image) (fp : BitVec 32)
    (k : Nat) (es : Trace) (z : Point) : Prop where
  path : (a.ready m).WideExecution (outerEnv r k) fp es ⟨z.cpu,fp⟩
  bound : es.length ≤ (a.ready m).bound
  result : (a.ready m).Result z.cpu
  keeps : ∀ p, (ownership b (stack r.start) fixed).protected p → ¬(a.ready m).body.scope.exclusive p →
    z.cpu.mem.cells p = y.cpu.mem.cells p
  readable : ∀ p, (ownership b (stack r.start) fixed).protected p → Readable z.cpu.mem y.cpu.mem p
  writable : ∀ p, (ownership b (stack r.start) fixed).exclusive p → y.cpu.mem.canWrite p 1 = true →
    z.cpu.mem.canWrite p 1 = true
  allowed : Allowed (ownership b (stack r.start) fixed) es

variable (a : Sent r entries tick x y v) (m : DigestImage r image)

theorem wide_pair {kb : Nat} (other : Sent d entries kb z t w) (ri : DigestImage d image)
    (level : r.top = d.top) (fp fq : BitVec 32) (la lb : Nat) :
    ∃ es u o, a.Wide m fp la es u ∧ other.Wide ri fq lb es o := by
  have eq : r.start.sp = d.start.sp := by unfold Runtime.top at level;bv_omega
  have level' : y.cpu.sp = t.cpu.sp := by rw [a.launch.frame.level,other.launch.frame.level,eq]
  have same := (a.admitted m).same (other.admitted ri) level'
    (a.launch.link.trans other.launch.link.symm)
  have publicData : Crypto.Kzg.CellChallenge.ARM64.Qualified.Public (a.ready m).toEntry (other.ready ri).toEntry := by
    exact same
  obtain ⟨outA,first,trA,pathA,boundA,resA,keepA,readA,writeA,accessA⟩ :=
    (a.ready m).execute_wide (a.delegate m) (outerEnv r la) fp
  obtain ⟨outB,second,trB,pathB,boundB,resB,keepB,readB,writeB,accessB⟩ :=
    (other.ready ri).execute_wide (other.delegate ri) (outerEnv d lb) fq
  have equalTrace := Crypto.Kzg.CellChallenge.ARM64.Qualified.trace_public (Crypto.Kzg.CellChallenge.ARM64.Qualified.Public.enough publicData) trA trB
  have head : (a.ready m).head = (other.ready ri).head := publicData.initial (a.ready m).front (other.ready ri).front
  rw [← equalTrace,← head] at pathB boundB accessB
  exact ⟨(a.ready m).head ++ first,⟨outA⟩,⟨outB⟩,
    ⟨pathA,boundA,resA,keepA,readA,writeA,accessA⟩,⟨pathB,boundB,resB,keepB,readB,writeB,accessB⟩⟩

theorem completed {k : Nat} {fp : BitVec 32}
    (h : a.Wide m fp k es z) : Hashed base b q entries z.cpu := by
  have result := h.result
  have entry := a.admitted m
  refine ⟨a.pending.input.toTranscript,result.returned.trans a.launch.link,
    result.status,(congrFun result.abi.nonvolatile 6).trans (a.launch.saved5.trans a.pending.dest),
    (congrFun result.abi.nonvolatile 7).trans (a.launch.saved6.trans a.pending.result),?_⟩
  rw [← entry.data.resultPtr]
  rw [CellChallenge.ethLib_bytes]
  exact result.value

#print axioms wide_pair
#print axioms completed
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
