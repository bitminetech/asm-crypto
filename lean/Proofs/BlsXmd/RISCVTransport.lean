import Proofs.BlsXmd.RISCVWorker
import Proofs.HMACSHA256.BorrowedNative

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

theorem agree_reg (h : BorrowAgreement c.sc.protected t u) (r : Reg) : u.reg r = t.reg r := by
  simp only [CPU.reg,h.registers]

theorem ABI.transport (h : ABI (c.cpu s) (c.cpu t)) (agree : BorrowAgreement c.sc.protected t u) :
    ABI s u :=
  ⟨⟨(agree_reg agree _).trans h.gp,(agree_reg agree _).trans h.tp⟩,
    (agree_reg agree _).trans h.stack,fun i => (agree_reg agree _).trans (h.saved i)⟩

theorem encoded_real {r : Addr} {v : ByteList}
    (enc : EncodedByteList (c.cpu s).mem r v) : EncodedByteList s.mem r v :=
  ⟨(restricted_read64 _ _ _).symm.trans enc.size,
   (restricted_read64 _ _ _).symm.trans enc.offset,
   (restricted_read64 _ _ _).symm.trans enc.count,
   fun j => (restricted_read8 _ _ _).symm.trans (enc.bytes j)⟩


structure Return (c : Context) (s t : CPU) (code : Addr) : Prop where
  status : t.reg 10#5 = code
  returned : t.pc = s.reg 1#5
  abi : ABI s t
  frame : ∀ q, c.sc.protected q → ¬c.sc.exclusive q → t.mem.cells q = s.mem.cells q

theorem Path.result {code : Addr} (run : Path c s events t)
    (agree : BorrowAgreement c.sc.protected t u) (status : (c.cpu t).reg 10#5 = code)
    (pc : (c.cpu t).pc = (c.cpu s).reg 1#5) (abi : ABI (c.cpu s) (c.cpu t)) :
    Return c s u code :=
  ⟨(agree_reg agree _).trans status,agree.pc.symm.trans pc,abi.transport agree,
    fun q held away => (agree.memory q held).symm.trans (run.frame q away)⟩

structure WorkerResult (p : Plan c) (s t : CPU) : Prop extends Return c s t 0 where
  value : ∃ v : ByteList, v.WellFormed ∧ v.size = p.uniform.bytes ∧ v.offset = 24 ∧
    reference p.msg p.dst p.n = .ok v.bytes ∧ EncodedByteList t.mem p.uniform.base v

theorem WorkerPost.result (r : WorkerPost p (c.cpu s) (c.cpu t))
    (run : Path c s events t) (agree : BorrowAgreement c.sc.protected t u) : WorkerResult p s u := by
  have enc := encoded_real (c := c) (s := t) r.output
  have output := enc.preserved (output_valid p.capacity) (Nat.le_refl p.uniform.bytes)
    p.valid (after := u.mem) (fun q held => (agree.memory q (.inr (p.outputHeld q held))).symm)
  exact ⟨run.result agree r.success r.returned r.abi,_,output_valid p.capacity,rfl,rfl,
    ethlib _ _ _ p.length,output⟩

#print axioms agree_reg
#print axioms ABI.transport
#print axioms encoded_real
#print axioms Path.result
#print axioms WorkerPost.result

end Crypto.BlsXmd.RISCV64
