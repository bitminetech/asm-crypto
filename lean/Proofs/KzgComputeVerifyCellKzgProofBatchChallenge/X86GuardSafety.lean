import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86HeaderAccess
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

open Crypto.Kzg.FrMul.X86_64 (DataPermitted push_grants pushInstruction)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append)
open Crypto.HMACSHA256.X86_64 (saveSlots)
namespace GuardTrace

private theorem append {l h : List Instr} (a : DataGrants auth l s)
    (c : Grants auth h (execute l s)) : Grants auth (l ++ h) s := by
  induction l generalizing s with
  | nil => exact c
  | cons i rest ih => exact ⟨a.1,ih a.2 c⟩

theorem verified (a : EntryData s b q fixed) (h : AccessRights b (stack s) fixed auth) :
    Grants auth Block.entry.code s := by
  have pushes : DataGrants auth saveCode s := by
    rw [saveCode,data_grants_append]
    have top : s.regs.get .rsp = (spill s).base + BitVec.ofNat 64 (8 * saveSlots.length) :=
      (BitVec.sub_add_cancel ..).symm
    refine ⟨push_grants saveSlots _ s a.live top ?_,⟨⟨[],rfl,by simp⟩,trivial⟩⟩
    exact fun off fit => h.store a.spill_valid (fun p hit => .inl (a.spill_inside p hit)) off fit
  rw [Block.code,entry_split]
  refine append pushes ?_
  rw [frame_effect s a.live,enter_bytes,capacity_bytes]
  have args : Arguments (framed s) b q := a.arguments
  have localWrite := fun i fit =>
    h.store a.local_frame.valid (fun p hit => .inl (a.local_inside p hit)) i fit
  have first : DataPermitted auth ⟨true,(framed s).regs.get .rsp,8⟩ := by
    simpa [locals,saved] using localWrite 0 (by change _ ≤ 24;decide)
  have next : DataPermitted auth ⟨true,(framed s).regs.get .rsp + 8#64,8⟩ :=
    localWrite 8 (by change _ ≤ 24;decide)
  simp (config := {decide := true}) [Grants,capture,enterOps,capacityOps,localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
    fromReg,Ea.addr,Ea.offset,Size.bytes,step,Cpu.stopped,Cpu.readOperand,Cpu.getReg,Value.trunc_q,args.live,Cpu.setReg,Cpu.writeOperand,
    Value.writeView_q,Regs.get_set_ne,Regs.get_set_same,Cpu.writeMem,Cpu.setRip,Cpu.setFlags,
    args.commitments,args.commitmentIndices,args.dest]
  exact ⟨h.header a.regions.commitments (by simp [Buffers.shared]) 16 (by decide),first,
    h.header a.regions.commitmentIndices (by simp [Buffers.shared]) 16 (by decide),next,
    h.capacity a.regions.toValid⟩

#print axioms verified
end GuardTrace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
