import Proofs.BlsXmd.RISCVTransport

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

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



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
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
variable {msg : Input p p.msg} {dst : Input p p.dst}


open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots FrameSlot HmacRoutine
  enteredFrame_memory enteredFrame_reg enteredFrame_pc enteredFrame_sp restoredFrame_memory
  returned_other_register epilogue_restores prologueEvents epilogueEvents spillEvents
  runOps runOpsEvents enter_events return_events enter_frame return_frame runRange
  entered_decoded returned_decoded)

open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
variable {base : Addr}

def programRegion (c : Context) : Region := ⟨c.base,byteLength c.image.chunks+2⟩

/-- Caller grants cover only these input buffers, loaded image and private writable regions. -/
structure Grants (msg : Input p p.msg) (dst : Input p p.dst) (s : CPU) : Prop where
  shared : ∀ q, c.sc.shared q → msg.region.Contains q ∨ dst.region.Contains q ∨
    (lengthRegion s).Contains q ∨ (domainRegion c).Contains q ∨
    (programRegion c).Contains q ∨ (callerImage c.sha).Contains q
  exclusive : ∀ q, c.sc.exclusive q → p.work.Contains q ∨ p.uniform.Contains q ∨
    p.save.Contains q ∨ (stackRegion p.sp 480).Contains q
  apart : ∀ q, c.sc.shared q → ¬c.sc.exclusive q

structure Call (base : Addr) where
  context : Context
  entry : context.base = base
  plan : Plan context
  msg : Input plan plan.msg
  dst : Input plan plan.dst
  cpu : CPU
  code : ReadyCode context cpu
  codeFits : (programRegion context).Valid
  stackFits : 592 ≤ (cpu.reg 2#5).toNat
  rights : Grants msg dst cpu
  ready : Enter plan msg dst (context.cpu cpu)
  workHeader : (cpu.mem.read64 plan.work.base).toNat = plan.work.bytes
  outputHeader : (cpu.mem.read64 plan.uniform.base).toNat = plan.uniform.bytes
  msgSize : msg.size < 2^64
  dstSize : dst.size < 2^64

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

def Call.Result (a : Call base) (out : CPU) : Prop := WorkerResult a.plan a.cpu out

def Call.Public (a b : Call base) : Prop :=
  WorkerPublic a.msg a.dst (a.context.cpu a.cpu) b.msg b.dst (b.context.cpu b.cpu)

theorem Call.execute (a : Call base) (env : a.Environment) :
    ∃ out log, a.Run env log out ∧ a.Result out ∧
      WorkerTrace a.plan a.msg a.dst (a.context.cpu a.cpu) log ∧ Allowed a.context.sc log := by
  obtain ⟨t,log,path,result,trace⟩ := a.ready.worker a.code
  obtain ⟨final,out,ran,state,sys,eq,access⟩ :=
    path.scheduled env.schedule 0 a.cpu (.refl _ _) env.board env.initial
  exact ⟨out,log,⟨final,ran,state,sys⟩,result.result path eq,trace,access⟩

#print axioms Call.execute

end Crypto.BlsXmd.RISCV64
