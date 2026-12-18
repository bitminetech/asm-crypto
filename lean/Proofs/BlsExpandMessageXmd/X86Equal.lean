import Proofs.BlsExpandMessageXmd.X86Trace
import Proofs.BlsExpandMessageXmd.X86Result

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsExpandMessageXmd.X86_64

open Crypto.BlsXmd hiding Path
open Crypto.BlsXmd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event DataByte platformState)
open Crypto.X86_64.Linked (Family LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.HMACSHA256.X86_64 (localAccesses PermittedAccesses copyByte rangeEvents)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64 (NativeSerial SameContext byteView ReportedAccess ScheduledExecution)
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (authorized_event ScopedAuthority)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)


variable {c d : Context} {s t u v : Cpu} {ev trace : List Event} {a b : ByteArray}

variable {off : Nat} {ops : List Instr} {j : Bool}

open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid
  regionSlice_inside regionSlices_disjoint EncodedByteList)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_aligned)
open Crypto.X86_64 (byteView_read byteView_read64)

variable {w : Region} {sp : Val} {site : HashSite}

open Crypto.BlsXmd.ARM64 (Holds Writes)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.Kzg.Challenge.X86_64 (move_q lea_q store_imm_q store_reg_q move_imm_d)
open Crypto.X86_64 (dataAccesses operandAccess byteView_write64 byteView_write)
open Crypto.BlsXmd.ARM64 (headerMem encoded_packet header_frame)

open Crypto.BlsXmd.ARM64 (Same part_mem part_byte)

open Crypto.BlsXmd.ARM64 (read_slice addr_ne)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps)

variable {i k n : Nat}

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)


open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Val}

structure Call (base : Val) where
  context : Context
  entry : target context = base
  cpu : Cpu
  code : LoadedBoth context cpu
  workerFits : (programRegion context).Valid
  wrapperFits : (outerRegion context).Valid
  request : Request context cpu

abbrev Call.Environment (a : Call base) := a.context.Environment

def Call.Run (a : Call base) (env : a.Environment) (events : List Event) (out : Cpu) : Prop :=
  Scheduled a.context env 0 a.cpu events out

def Call.Result (a : Call base) (out : Cpu) : Prop :=
  Crypto.BlsExpandMessageXmd.X86_64.Result a.request out

theorem Call.execute (a : Call base) (env : a.Environment) :
    ∃ out log, a.Run env log out ∧ a.Result out ∧ Trace a.request log ∧ Allowed a.context log := by
  obtain ⟨t,log,path,post,trace⟩ := a.request.run a.code
  obtain ⟨m,ran,eq,access⟩ := path.scheduled env 0 a.cpu.mem (.refl _ _)
  exact ⟨_,log,ran,post.transport path eq,trace,access⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun a => a.context.sc
  accesses e := [eventAccess e]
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
  obtain rfl := List.mem_singleton.mp h
  exact access e hit

theorem timing_wrapper : specification.Timing := by
  intro base a b ea eb same profile
  change Call base at a b
  obtain ⟨u,xs,ra,_,l,_⟩ := a.execute ea
  obtain ⟨v,ys,rb,_,r,_⟩ := b.execute eb
  have eq := Trace.public same l r
  rw [← eq] at rb
  exact ⟨u,v,xs,_,⟨ra,rfl⟩,⟨rb,rfl⟩⟩

namespace bls_expand_message_xmd

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete_wrapper timing_wrapper (fun _ _ => 1) (fun run => run.1)

end bls_expand_message_xmd

#print axioms Call.execute
#print axioms complete_wrapper
#print axioms timing_wrapper
#print axioms bls_expand_message_xmd.equal

end Crypto.BlsExpandMessageXmd.X86_64
