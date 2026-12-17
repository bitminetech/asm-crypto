import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestEvents
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000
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
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X86_64 (DataByte)

namespace DigestArgs

open Crypto.Baseline (CallAccess)

def trace (base sp : Address) (b : Buffers) (q : Request) :=
  events (base + BitVec.ofNat 64 Block.hashArgs.offset) sp b q

theorem data (ctx : IndexMark.Context base b stk fixed s) (h : Working s b q q.m) :
    Grants ctx.auth Block.hashArgs.code s := by
  have place := h.dest
  have count := h.m
  have work := b.scaled_work q.m q.n
  rw [BitVec.add_assoc] at work
  obtain ⟨valid,align,sub⟩ := h.ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  rw [Block.code,hashArgs_bytes]
  have live := h.live
  have read : Crypto.Kzg.CellChallenge.X86_64.Guard.Read ctx.auth (s.regs.get .rsp) := by
    simpa [locals] using ctx.rights.word h.frame.valid
      (fun p hit => .inr (.inl (ctx.inside p hit))) 0 (by change _ ≤ 24;decide)
  have write : Iteration.Writable ctx.auth (b.work q.m q.n).base := by
    rintro p ⟨j,lt,rfl⟩
    exact ctx.rights.write _ (.inr (.inl (sub _ (caller_region_contains_offset _ valid j lt))))
  simp only [hashArgsOps,Grants]
  rw [step_lea _ _ _ live rfl,step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_imulr .q .rcx (.reg .rax) (some 2112#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_imulr .q .rax (.reg .rsi) (some 48#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_lea _ .rsi _ (by exact live) rfl,step_lea _ .rdx _ (by exact live) rfl,
    step_lea _ .rax _ (by exact live) rfl]
  simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Scale.toVal,Regs.get_set_ne,BitVec.add_assoc,place,count,work]
  exact ⟨read,write⟩

#print axioms data
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
