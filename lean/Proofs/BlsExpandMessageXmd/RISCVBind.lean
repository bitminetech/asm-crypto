import Proofs.BlsExpandMessageXmd.RISCVCall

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

variable (r : Request c s)

theorem Request.source (ok : route s = .expand) {b : Addr} (x : Source c s b)
    (sent : Sent c s t) : (r.input ok x).Encoded t := by
  have same := r.saved (r.separate (a := x.region) x.held r.slotsHeld)
  have enc := x.encoded.preserved x.layout x.accessible x.valid same
  change EncodedByteList t.mem b x.value
  rw [sent.mem];exact enc

theorem Request.worker (ok : route s = .expand) (st : Sent c s t) :
    Enter (r.plan ok) (r.input ok r.message) (r.input ok r.tag) t := by
  have lengthReg : lengthRegion t = lengthRegion s := by
    unfold lengthRegion;rw [st.args _ (by decide) (by decide)]
  have lit := r.saved (r.separate (a := domainRegion c) r.literalHeld r.slotsHeld)
  have data := lit.bytes (i := 0) r.literalValid (a := oversizeDstPrefix)
    (by simpa [addr] using r.literal) (by change 0+17 ≤ 17;decide)
  refine ⟨st.pc,?_,?_,st.aligned,r.innerHeld,?_,
    st.args _ (by decide) (by decide),st.args _ (by decide) (by decide),
    st.args _ (by decide) (by decide),st.args _ (by decide) (by decide),
    r.source ok r.message st,r.source ok r.tag st,?_,?_,?_,?_,?_,
    ⟨r.literalAligned,r.literalValid,r.literalHeld,r.separate r.literalHeld r.scratch.held,?_⟩,
    r.separate r.literalHeld r.uniform.held,r.separate r.literalHeld r.innerHeld⟩
  · rw [st.sp];rfl
  · rw [st.args _ (by decide) (by decide)];exact r.lengthAligned
  · rw [st.mem];exact r.rights.keep (save_writes s)
  · rw [lengthReg];exact r.lengthValid
  · rw [lengthReg];exact r.lengthHeld
  · rw [lengthReg];exact r.separate r.lengthHeld r.innerHeld
  · rw [st.mem,st.args _ (by decide) (by decide)]
    change (start s).mem.read64 (s.reg 12#5) = BitVec.ofNat 64 (len s).toNat
    rw [BitVec.ofNat_toNat]
    have h := r.kept_length
    rw [len,start,enteredFrame_reg _ _ _ (by decide)] at h
    exact h
  · rw [st.mem]
    change (start s).mem.read64 (s.reg 14#5) = BitVec.ofNat 64 r.uniform.extent
    rw [← r.uniform.size,BitVec.ofNat_toNat]
    have h := r.kept_size
    rw [outSize,start,enteredFrame_reg _ _ _ (by decide)] at h
    exact h
  · rw [st.mem];simpa [addr] using data

#print axioms Request.source
#print axioms Request.worker

end Crypto.BlsExpandMessageXmd.RISCV64
