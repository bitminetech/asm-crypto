import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestArgs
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

def events (pc sp : Address) (b : Buffers) (q : Request) : Trace :=
  [(pc,hashArgsOps[0],[]),
   (pc+3#64,hashArgsOps[1],[⟨false,sp,8⟩]),
   (pc+7#64,hashArgsOps[2],[]),
   (pc+14#64,hashArgsOps[3],[]),
   (pc+18#64,hashArgsOps[4],[]),
   (pc+26#64,hashArgsOps[5],[]),
   (pc+30#64,hashArgsOps[6],[]),
   (pc+35#64,hashArgsOps[7],[⟨true,(b.work q.m q.n).base,8⟩])]

theorem observed (h : Working s b q q.m) :
    Block.hashArgs.trace s = events s.rip (s.regs.get .rsp) b q := by
  have place := h.dest
  have count := h.m
  have work := b.scaled_work q.m q.n
  rw [BitVec.add_assoc] at work
  rw [Block.trace,Block.code,hashArgs_bytes]
  have live := h.live
  simp only [hashArgsOps,parentTrace,observes_eq]
  rw [step_lea _ _ _ live rfl,step_mov_reg_mem _ _ _ (by exact live) rfl,
    step_imulr .q .rcx (.reg .rax) (some 2112#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_imulr .q .rax (.reg .rsi) (some 48#64) (by exact live) (by decide) rfl]
  dsimp only
  rw [step_lea _ .rsi _ (by exact live) rfl,step_lea _ .rdx _ (by exact live) rfl,
    step_lea _ .rax _ (by exact live) rfl]
  simp (config := {decide := true}) [events,hashArgsOps,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
    Scale.toVal,Regs.get_set_ne,BitVec.add_assoc,place,count,work]

#print axioms observed
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
