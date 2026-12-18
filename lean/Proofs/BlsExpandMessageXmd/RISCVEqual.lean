import Proofs.BlsExpandMessageXmd.RISCVResult
import Proofs.BlsExpandMessageXmd.RISCVTrace

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsExpandMessageXmd.RISCV64

open Crypto.BlsXmd
open Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events trace : Events} {a : ByteArray}

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (execute_append observations_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data read_slice)
variable {seed : Bool}


open Crypto.BlsXmd.ARM64 (zeroBlock withLength length_size triple_frame triple_data trunc_nat)
open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte read_word)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)



open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot HmacRoutine
  enteredFrame_memory enteredFrame_reg enteredFrame_pc enteredFrame_sp restoredFrame_memory
  returned_other_register epilogue_restores prologueEvents epilogueEvents spillEvents
  runOps runOpsEvents enter_events return_events enter_frame return_frame runRange
  entered_decoded returned_decoded)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Addr}


variable {v w : CPU} {d : Context}

structure Call (base : Addr) where
  context : Context
  entry : target context = base
  cpu : CPU
  code : Loaded context cpu
  workerFits : (programRegion context).Valid
  wrapperFits : (outerRegion context).Valid
  request : Request context (context.cpu cpu)

structure Call.Environment (a : Call base) where
  schedule : MemorySchedule a.context.sc.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess a.context.sc (event tick state)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine a.cpu

def Call.Run (a : Call base) (env : a.Environment) (events : Events) (out : CPU) : Prop :=
  ∃ final, Schedule env.schedule 0 env.machine a.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

def Call.Result (a : Call base) (out : CPU) : Prop :=
  Crypto.BlsExpandMessageXmd.RISCV64.Result a.request out

theorem Call.execute (a : Call base) (env : a.Environment) :
    ∃ out log, a.Run env log out ∧ a.Result out ∧ Trace a.request log ∧ Allowed a.context.sc log := by
  obtain ⟨t,log,path,post,trace⟩ := a.request.run a.code
  obtain ⟨final,out,ran,state,sys,eq,access⟩ :=
    Crypto.BlsXmd.RISCV64.Path.scheduled path env.schedule 0 a.cpu (.refl _ _) env.board env.initial
  exact ⟨out,log,⟨final,ran,state,sys⟩,post.transport path eq,trace,access⟩

noncomputable def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => List Access → Nat
  scope := fun a => a.context.sc
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Call.Result
  stepBound := fun a => a.request.bound
  scheduled := Call.Run
  costed := fun a env profile events out cost => a.Run env events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SameRequest a.request b.request

theorem complete_wrapper : specification.Complete := by
  intro base a env
  obtain ⟨out,log,run,result,tr,access⟩ := Call.execute a env
  refine ⟨out,log,run,tr.bound,result,?_⟩
  intro e hit x h
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  exact access e hit a ha

theorem timing_wrapper : specification.Timing := by
  intro base a b ea eb same profile
  change Call base at a b
  obtain ⟨u,xs,ra,_,l,_⟩ := a.execute ea
  obtain ⟨v,ys,rb,_,r,_⟩ := b.execute eb
  have eq := Trace.public same l r
  rw [← eq] at rb
  exact ⟨u,v,xs,_,⟨ra,rfl⟩,⟨rb,rfl⟩⟩

namespace bls_expand_message_xmd

noncomputable def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_wrapper timing_wrapper (fun _ _ => 1) (fun run => run.1)

end bls_expand_message_xmd

#print axioms Call.execute
#print axioms complete_wrapper
#print axioms timing_wrapper
#print axioms bls_expand_message_xmd.equal

end Crypto.BlsExpandMessageXmd.RISCV64
