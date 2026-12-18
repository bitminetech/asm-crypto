import Proofs.BlsExpandMessageXmd.RISCVRun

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

open Crypto.BlsFp6Mul.RISCV64 (restrictPerm)
open Crypto.ARM64.Imported (SameCellsOn)

theorem owned_cell {q : Addr} (owned : c.sc.exclusive q) (s : CPU) :
    (c.cpu s).mem.cells q = s.mem.cells q := by
  have held : c.sc.protected q := .inr owned
  change (restrictMem c.sc s.mem).cells q = _
  unfold restrictMem
  cases eq : s.mem.cells q with
  | none => simp [eq]
  | some pair =>
    obtain ⟨perm,byte⟩ := pair
    cases perm <;> simp [eq,restrictPerm,held,owned]

theorem real_frame {r : Region} (owns : ∀ q, r.Contains q → c.sc.exclusive q)
    (same : Same (c.cpu s).mem (c.cpu t).mem r)
    (mem : SameCellsOn c.sc.protected t.mem u.mem) : Same s.mem u.mem r := by
  intro q h
  have grant := owns q h
  rw [← mem q (.inr grant),← owned_cell grant t,same q h,owned_cell grant s]

def Request.reference (r : Request c s) :=
  result r.message.value.bytes r.tag.value.bytes (len s).toNat r.scratch.extent r.uniform.extent

theorem Request.status (r : Request c s) : (route s).code = r.reference.1 := by
  rw [route_code,msg,dst,work,outSize,r.message.count,r.tag.count,r.scratch.size,r.uniform.size]
  rfl

theorem Request.success (r : Request c s) (ok : route s = .expand) :
    r.reference = (0,some r.output.bytes) ∧ r.output.WellFormed := by
  obtain ⟨lenOK,scratchOK,capacity⟩ := r.enough.mp ok
  exact ⟨BlsXmd.success _ _ _ _ _ lenOK scratchOK capacity,output_valid capacity⟩

theorem Request.failure (r : Request c s) (no : route s ≠ .expand) :
    r.reference.1 ≠ 0 ∧ r.reference.2 = none := by
  have code : r.reference.1 ≠ 0 := by
    rw [← r.status]
    generalize route s = x at no ⊢
    cases x <;> first | contradiction | decide
  exact ⟨code,if_neg code⟩

structure Result (r : Request c (c.cpu s)) (out : CPU) : Prop extends Return c s out r.reference.1 where
  value : match r.reference.2 with
    | some bytes =>
      let v : ByteList := ⟨r.uniform.extent,24,bytes⟩
      v.WellFormed ∧ EncodedByteList out.mem r.uniform.region.base v
    | none => Same s.mem out.mem r.uniform.region ∧ Same s.mem out.mem r.scratch.region
  enough : (len (c.cpu s)).toNat ≤ maxLength →
    required r.message.value.bytes.size r.tag.value.bytes.size ≤ r.scratch.extent →
    24+(len (c.cpu s)).toNat ≤ r.uniform.extent → out.reg 10#5 = 0

theorem Post.transport {r : Request c (c.cpu s)} (post : Post r (c.cpu t))
    (path : Run c s events t) (mem : BorrowAgreement c.sc.protected t u) : Result r u := by
  have ret : Return c s u r.reference.1 := Crypto.BlsXmd.RISCV64.Path.result path mem
    (post.status.trans r.status) post.returned post.abi
  refine ⟨ret,?_,?_⟩
  · by_cases ok : route (c.cpu s) = .expand
    · obtain ⟨ref,valid⟩ := r.success ok
      rw [ref]
      have enc := encoded_real (s := t) (c := c) (post.good ok)
      exact ⟨valid,enc.preserved valid (Nat.le_refl r.uniform.extent) r.uniform.valid
        (fun q h => (mem.memory q (.inr (r.uniform.held q h))).symm)⟩
    · rw [(r.failure ok).2]
      obtain ⟨out,work⟩ := post.failed ok
      exact ⟨real_frame r.uniform.held out mem.memory,real_frame r.scratch.held work mem.memory⟩
  · intro lenOK workOK outOK
    have ok := r.enough.mpr ⟨lenOK,workOK,outOK⟩
    rw [ret.status,(r.success ok).1]

#print axioms owned_cell
#print axioms real_frame
#print axioms Request.status
#print axioms Request.success
#print axioms Request.failure
#print axioms Post.transport

end Crypto.BlsExpandMessageXmd.RISCV64
