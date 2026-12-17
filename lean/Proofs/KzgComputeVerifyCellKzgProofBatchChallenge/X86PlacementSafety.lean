import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86PlacementTrace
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

namespace Placement

open Crypto.Kzg.CellChallenge.X86_64.Guard (Read)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)

theorem checked (ctx : IndexMark.Context base b stk fixed s)
    (v : b.Ready q) (a : LengthInputs s b q) (pos : Located base .request s) (localFrame : LocalFrame s b) :
    ctx.Checked (Block.request.trace s) (installed s) := by

  have placed := (a.start v localFrame).1
  refine ctx.block pos ?_ placed.live
  obtain ⟨valid,sub⟩ := v.inside b.request (by simp)
  have h := ctx.rights
  have store (i : Nat) (fit : i + 8 ≤ 56) :=
    h.store valid (fun p hit => .inr (.inl (sub p hit))) i fit
  have first : DataPermitted ctx.auth ⟨true,b.request.base,8⟩ := by
    simpa using store 0 (by decide)
  have count (i : Nat) (fit : i + 8 ≤ 24) :=
    h.word localFrame.valid (fun p hit => .inr (.inl (ctx.inside p hit))) i fit
  have m : Read ctx.auth (s.regs.get .rsp) := by simpa [locals] using count 0 (by decide)
  have cursor := h.store localFrame.valid (fun p hit => .inl (ctx.inside p hit)) 16 (by change 24 ≤ 24;decide)
  rw [Block.code,request_bytes]
  simp (config := {decide := true}) [Grants,requestOps,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,Size.bytes,step,Cpu.stopped,Cpu.readOperand,Cpu.getReg,Value.trunc_q,
    a.live,Cpu.setReg,Cpu.writeOperand,Value.writeView_q,Regs.get_set_ne,Regs.get_set_same,
    Cpu.writeMem,Cpu.setRip,Cpu.setFlags,a.commitments,a.commitmentIndices,a.cellIndices,
    a.cells,a.proofs,a.dest]
  exact ⟨h.header v.commitments (by simp [Buffers.shared]) 8 (by decide),
    h.header v.commitmentIndices (by simp [Buffers.shared]) 8 (by decide),
    h.header v.cellIndices (by simp [Buffers.shared]) 8 (by decide),
    h.header v.cells (by simp [Buffers.shared]) 8 (by decide),
    h.header v.proofs (by simp [Buffers.shared]) 8 (by decide),
    m,first,store 8 (by decide),count 8 (by decide),
    store 16 (by decide),
    store 24 (by decide),
    store 32 (by decide),
    store 40 (by decide),
    store 48 (by decide),
    cursor⟩
#print axioms checked
end Placement
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
