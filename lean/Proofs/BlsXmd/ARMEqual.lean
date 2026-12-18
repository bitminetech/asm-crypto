import Proofs.BlsXmd.ARMFull

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)

variable {msg : Input p p.msg} {dst : Input p p.dst}

open Crypto.HMACSHA256.ARM64 (writeWords_word frameEnterEvents frameReturnEvents enteredState
  savedRegister restoreState saveCode restoreCode)

open Crypto.BlsFp6Mul.RISCV64 (restricted_read8 restricted_read64)
open Crypto.Kzg.FrPow.ARM64 (HardwareFPCRFrames modelStep modelEnvironment)
open Crypto.HMACSHA256 (BorrowedNative)
local notation "Machine" => Crypto.ARM64.CallFrame.State

noncomputable def specification : BorrowedNative where
  State := Machine
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun a => a.context.sc
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result := Call.Result
  stepBound := fun a => a.plan.workerCost
  scheduled := Call.Run
  costed := fun a env profile events out cost => a.Run env events out ∧ cost = (events.map profile).sum
  samePublic := Call.Public

theorem complete_worker : specification.Complete := by
  intro base a env
  obtain ⟨out,log,run,result,tr,access⟩ := Call.execute a env
  refine ⟨out,log,run,tr.bound,result,?_⟩
  intro e hit x h
  obtain rfl := List.mem_singleton.mp h
  exact access e hit

theorem timing_worker : specification.Timing := by
  intro base a b ea eb same profile
  change Call base at a b
  obtain ⟨u,xs,ra,_,l,_⟩ := a.execute ea
  obtain ⟨v,ys,rb,_,r,_⟩ := b.execute eb
  have eq := WorkerTrace.public same a.ready b.ready a.code.worker_view b.code.worker_view l r
  rw [← eq.1] at rb
  exact ⟨u,v,xs,_,⟨ra,rfl⟩,⟨rb,rfl⟩⟩

namespace bls_xmd

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_worker timing_worker (fun _ _ => 1) (fun run => run.1)

end bls_xmd

#print axioms complete_worker
#print axioms timing_worker
#print axioms bls_xmd.equal

end Crypto.BlsXmd.ARM64
