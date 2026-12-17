import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HeldFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86TestSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86NextSegment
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

theorem Unchanged.held (a : Unchanged s u) (root : Cpu) (b : Buffers)
    (platform : platformState u = platformState s) : HeldFrame root b s u :=
  HeldFrame.same b root a.memory platform

namespace Iteration
variable {i : Fin (j.size q)} {root : Cpu}

theorem args_held (e : EntryData root b q fixed)
    (a : Compared s u b q j.phase i.val) (pos : Located base (itemBlock j.phase) u)
    (platform : platformState ((itemBlock j.phase).eval u) = platformState u)
    : HeldFrame root b u ((itemBlock j.phase).eval u) := by
  have ready := a.head.data.ready
  have lt : i.val < j.phase.count q := by rw [← j.count_eq ready.lengths];exact i.isLt
  cases j with
  | commit =>
    exact HeldFrame.store e ready i (a.commit_args (i := i)).1.written platform
  | proof =>
    have eq := (a.proof_args (i := ⟨i.val,lt⟩)).1.written
    refine ⟨?_,?_,platform⟩ <;> change Same _ (byteView (execute proofArgs u).mem) _ <;>
      rw [eq] <;> exact fun _ _ => rfl
  | cell =>
    have eq := (a.parse_args (i := ⟨i.val,lt⟩) (base := base) pos).1.unchanged
    exact HeldFrame.same b root eq platform

theorem advance_held (j : Iteration) (s : Cpu)
    (live : s.ms = none) (pos : Located base (nextBlock j.phase) s)
    (valid : BranchTargets base) (e : EntryData root b q fixed)
    (level : s.regs.get .rsp = root.regs.get .rsp - 72#64)
    (platform : platformState (advanceLoop s j.phase) = platformState s) :
    HeldFrame root b s (advanceLoop s j.phase) := by
  have back : s.rip + backBytes j.phase = base + BitVec.ofNat 64 (testBlock j.phase).offset := by
    unfold Located at pos
    rw [pos,BitVec.add_assoc]
    cases j <;> rfl
  have target : canonical (s.rip + backBytes j.phase) = true := by rw [back];exact valid _
  have unchanged (n : Val) (p : platformState (increment s n) = platformState s) :
      HeldFrame root b s (increment s n) :=
    HeldFrame.localWrite e (s.mem.readSize .q (counter s) + 1#64) level rfl p
  cases j with
  | commit => rw [phase,advanceLoop,commit_advance s live target] at platform ⊢;exact unchanged _ platform
  | proof => rw [phase,advanceLoop,proof_advance s live target] at platform ⊢;exact unchanged _ platform
  | cell => rw [phase,advanceLoop,cell_advance s live target] at platform ⊢;exact unchanged _ platform

#print axioms args_held
#print axioms advance_held
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
