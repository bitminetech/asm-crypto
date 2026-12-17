import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMHeldFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMTestSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMNextSegment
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

theorem Unchanged.held (a : Unchanged s u) (root : State) (b : Buffers)
    : HeldFrame root b s u :=
  HeldFrame.same b root a.memory a.fixed

namespace Iteration
variable {i : Fin (j.size q)} {root : State}

private theorem commit_fixed (u : State) (b : Buffers) (q : Request) (i : Nat)
    (grant : u.mem.canWrite (b.slot q.m i).base 8 = true)
    (place : u.readReg64 .x24 = b.request.base)
    (cursor : u.readReg64 .x28 = BitVec.ofNat 64 i) :
    FixedCPU u (runDecoded commitArgs u) := by
  rw [commitArgs_bytes]
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at place cursor
  constructor <;> simp (config := {decide := true}) [commitArgsOps,runDecoded,execInstWithSvc,execAddSubImm,
    evalAddSub,addWithCarry64_add,execDataProc3,execMoveWide,State.readReg,State.writeReg,
    State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,
    place,cursor,execStr,extendVal,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    MemWidth.bytes,State.setMem,b.slot_base q.m i,grant]

theorem args_held (e : EntryData root b q fixed)
    (a : Compared s u b q j.phase i.val) (pos : Located base (itemBlock j.phase) u)
    (write : ∀ p, b.scratch.Contains p → u.mem.canWrite p 1 = true)
    : HeldFrame root b u ((itemBlock j.phase).eval u) := by
  have ready := a.head.data.ready
  have lt : i.val < j.phase.count q := by rw [← j.count_eq ready.lengths];exact i.isLt
  cases j with
  | commit =>
    have platform := commit_fixed u b q i.val (ready.slot_writable i _ write)
      a.head.data.dest a.head.position
    exact HeldFrame.store e ready i (a.commit_args (i := i) write).1.written platform
  | proof =>
    have eq := (a.proof_args (i := ⟨i.val,lt⟩)).1.written
    exact HeldFrame.same b root eq ⟨rfl,rfl,rfl,rfl⟩
  | cell =>
    have eq := (a.parse_args (i := ⟨i.val,lt⟩) (base := base) pos).1.unchanged
    exact HeldFrame.same b root eq ⟨rfl,rfl,rfl,rfl⟩

theorem advance_held (j : Iteration) (s : State) (root : State) (b : Buffers) :
    HeldFrame root b s (advanceLoop s j.phase) := by
  have unchanged (n : Address) : HeldFrame root b s (increment s n) :=
    HeldFrame.same b root rfl ⟨rfl,rfl,rfl,rfl⟩
  cases j <;> simp only [phase,advanceLoop,commit_advance,proof_advance,cell_advance] <;>
    exact unchanged _

#print axioms args_held
#print axioms advance_held
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
