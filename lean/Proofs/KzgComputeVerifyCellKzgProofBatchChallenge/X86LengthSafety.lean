import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LengthTrace
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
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

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}
open Crypto.Poly1305.X86_64 (localAccesses)

namespace Counts

open Crypto.Kzg.CellChallenge.X86_64.Guard (Read)

theorem frame (ok : Active r x) : LocalFrame x.cpu b := by
  have eq : locals x.cpu = locals (saved r.start) := by
    unfold locals saved
    rw [ok.level,framed_stack];rfl
  constructor <;> rw [eq]
  · exact r.entry.local_frame.valid
  · exact r.entry.local_frame.apart
  · exact r.entry.local_frame.inputs

theorem checkedA (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : BlockInputs s b q) (pos : Located base .lengthA s) (valid : BranchTargets base) (localFrame : LocalFrame s b) :
    ctx.Checked (Block.lengthA.trace s) (Block.lengthA.eval s) := by
  obtain ⟨_,keep,_⟩ := effectA a v pos valid
  refine ctx.block pos ?_ keep.live
  have grant := ctx.rights.header v.cellIndices (by simp [Buffers.shared]) 16 (by decide)

  have stack : Read ctx.auth (s.regs.get .rsp + 8#64) :=
    ctx.rights.word localFrame.valid (fun p hit => .inr (.inl (ctx.inside p hit)))
      8 (by change _ ≤ 24;decide)
  rw [Block.code,sizeA_bytes,matchA_bytes]
  simp (config := {decide := true}) [Grants,sizeAOps,matchAOps,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,Size.bytes,step,Cpu.stopped,a.live,Cpu.setReg,Cpu.writeOperand,
    Value.writeView_q,Regs.get_set_ne,Cpu.setRip,Cpu.setFlags,a.cellIndices]
  exact ⟨stack,grant⟩

#print axioms checkedA

theorem checkedB (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : LengthInputs s b q) (pos : Located base .lengthB s) (valid : BranchTargets base) :
    ctx.Checked (Block.lengthB.trace s) (Block.lengthB.eval s) := by
  obtain ⟨_,keep,_⟩ := effectB a v pos valid
  refine ctx.block pos ?_ keep.live
  have grant := ctx.rights.header v.cells (by simp [Buffers.shared]) 16 (by decide)
  rw [Block.code,sizeB_bytes,matchB_bytes]
  simp (config := {decide := true}) [Grants,sizeBOps,matchBOps,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,Size.bytes,
    a.cells]
  exact grant

#print axioms checkedB

theorem checkedC (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Valid q) (a : LengthInputs s b q) (pos : Located base .lengthC s) (valid : BranchTargets base) :
    ctx.Checked (Block.lengthC.trace s) (Block.lengthC.eval s) := by
  obtain ⟨_,keep,_⟩ := effectC a v pos valid
  refine ctx.block pos ?_ keep.live
  have grant := ctx.rights.header v.proofs (by simp [Buffers.shared]) 16 (by decide)
  rw [Block.code,sizeC_bytes,matchC_bytes]
  simp (config := {decide := true}) [Grants,sizeCOps,matchCOps,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,Size.bytes,
    a.proofs]
  exact grant

#print axioms checkedC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
