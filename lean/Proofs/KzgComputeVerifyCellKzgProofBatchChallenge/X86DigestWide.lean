import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestConnect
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

open Crypto.Kzg.ComputeChallenge.X86_64 (nested)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

namespace DigestArgs.Sent

def outerEnv (r : Runtime base b q fixed adx auth) (k : Nat) :
    Crypto.X86_64.Environment (ownership b (stack r.start) fixed) :=
  nested r.env k ⟨fun _ h => .inl h,fun _ h => h⟩

structure Wide (a : Sent r entries tick x y v) (m : DigestImage r image) (df : x.cpu.flags.df = false)
    (k : Nat) (es : Trace) (z : Point) : Prop where
  path : (a.ready m df).WideExecution (outerEnv r k) es z.cpu
  bound : es.length ≤ 13 + stepBound image (a.ready m df).args
  result : (a.ready m df).Result z.cpu
  keeps : ∀ p, (ownership b (stack r.start) fixed).protected p → ¬(a.ready m df).scope.exclusive p →
    z.cpu.mem.read p = y.cpu.mem.read p
  allowed : Allowed (ownership b (stack r.start) fixed) es

variable (a : Sent r entries tick x y v) (m : DigestImage r image) (df : x.cpu.flags.df = false)

theorem wide_pair {kb : Nat} (other : Sent d entries kb z t w) (ri : DigestImage d image)
    (level : r.top = d.top) (dg : z.cpu.flags.df = false) (la lb : Nat) :
    ∃ es u o, a.Wide m df la es u ∧ other.Wide ri dg lb es o := by
  have eq : r.start.regs.get .rsp = d.start.regs.get .rsp := by unfold Runtime.top at level;bv_omega
  have level' : y.cpu.regs.get .rsp = t.cpu.regs.get .rsp := by rw [a.launch.frame.level,other.launch.frame.level,eq]
  have same := (a.admitted df m).same (other.admitted dg ri) level'
    (a.launch.link.trans other.launch.link.symm)
  have publicData : Crypto.Kzg.CellChallenge.X86_64.Guard.Public (a.ready m df).toEntry (other.ready ri dg).toEntry := by
    exact ⟨same.result,same.request,same.scratch,same.extent,same.stack,same.link,
      same.commitments,same.entries,same.table,same.commitmentIndices,same.cellIndices,same.cells,
      same.proofs,same.pointers⟩
  obtain ⟨outA,first,trA,pathA,boundA,resA,keepA,accessA⟩ :=
    (a.ready m df).execute_wide (a.delegate m df) (outerEnv r la)
  obtain ⟨outB,second,trB,pathB,boundB,resB,keepB,accessB⟩ :=
    (other.ready ri dg).execute_wide (other.delegate ri dg) (outerEnv d lb)
  have equalTrace := Crypto.Kzg.CellChallenge.X86_64.trace_public (Crypto.Kzg.CellChallenge.X86_64.Guard.Public.enough publicData) trA trB
  have head : (a.ready m df).head = (other.ready ri dg).head := publicData.head
  rw [← equalTrace,← head] at pathB boundB accessB
  exact ⟨(a.ready m df).head ++ first,⟨outA⟩,⟨outB⟩,
    ⟨pathA,boundA,resA,keepA,accessA⟩,⟨pathB,boundB,resB,keepB,accessB⟩⟩

theorem completed {k : Nat}
    (h : a.Wide m df k es z) : Hashed base b q entries z.cpu := by
  have result := h.result
  have entry := a.admitted df m
  refine ⟨a.pending.input.toTranscript,result.returned.trans a.launch.link,
    result.success,(result.saved 5).trans (a.launch.saved5.trans a.pending.dest),?_⟩
  rw [← entry.data.resultPtr]
  rw [CellChallenge.ethLib_bytes]
  exact result.value

#print axioms wide_pair
#print axioms completed
end DigestArgs.Sent
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
