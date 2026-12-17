import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ScreenReturn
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

theorem trace_same (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.rip = u.rip) (level : s.regs.get .rsp = u.regs.get .rsp) :
    Block.request.trace s = Block.request.trace u := by
  rw [Block.trace,Block.trace,Block.code,request_bytes]
  simp (config := {decide := true}) [parentTrace,observes_eq,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,BitVec.add_assoc,Cpu.setReg,Cpu.writeOperand,
      Value.writeView_q,Regs.get_set_ne,Regs.get_set_same,Cpu.writeMem,
      a.live,c.live,
      requestOps,pos,level,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,a.dest,
      c.commitments,c.commitmentIndices,c.cellIndices,c.cells,c.proofs,c.dest]
#print axioms trace_same
end Placement
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
