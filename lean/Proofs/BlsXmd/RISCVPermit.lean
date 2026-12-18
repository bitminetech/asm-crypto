import Proofs.BlsXmd.RISCVMix
import Proofs.BlsXmd.RISCVIndex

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

theorem Permitted.append (h : Permitted s events) (g : Permitted s trace) :
    Permitted s (events ++ trace) := by
  intro a hit
  rw [accesses,List.flatMap_append,List.mem_append] at hit
  exact hit.elim (h a) (g a)

theorem Stable.xorRights (h : Stable p s) : XorRights s := by
  have cap := p.bound
  have valid := p.window.valid
  constructor
  · intro j hj
    rw [h.work,h.data]
    have sep := regionSlices_disjoint p.work 8 64 368 32 valid (by decide) (by omega)
    exact caller_outside_delta _ (regionSlice_valid p.work 368 32 valid (by omega))
      _ (fun hit => sep _ ⟨part_byte valid 8 64 (by omega) j hj,hit⟩)

theorem Stable.mix_permitted (h : Stable p s) (pc : Addr) (n : Nat) (bound : n ≤ 4) :
    Permitted s (mixTrace pc (s.reg 20#5) (s.reg 24#5) n) := by
  have cap := p.bound
  have valid := p.window.valid
  have read := h.rights.load valid (fun q g => .inr (p.window.workHeld q g))
  have write := h.rights.store valid p.window.workHeld
  induction n with
  | zero => intro e hit;change e ∈ ([] : List Access) at hit;contradiction
  | succ j ih =>
    rw [mixTrace]
    apply (ih (by omega)).append
    intro e hit
    change e ∈ [Access.read (addr (s.reg 20#5) (8* j)) .double,
      .read (s.reg 20#5+(BitVec.ofNat 64 (8* j)+32)) .double,
      .write (addr (s.reg 24#5) (8* j)) .double] at hit
    rw [h.work,h.data,← show BitVec.ofNat 64 32 = (32 : Addr) by rfl,← BitVec.ofNat_add] at hit
    change e ∈ [Access.read (addr p.buf (8* j)) .double,.read (addr p.buf (8* j+32)) .double,
      .write (addr p.data (8* j)) .double] at hit
    simp only [p.buf_plus,p.data_plus,List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl
    all_goals simp only [Access.permitted,Width.bytes,Bool.and_eq_true,beq_iff_eq]
    all_goals refine ⟨addr_aligned _ _ p.window.aligned (by omega),?_⟩
    · exact read _ 8 (by omega)
    · exact read _ 8 (by omega)
    · exact write _ 8 (by omega)

#print axioms Permitted.append
#print axioms Stable.xorRights
#print axioms Stable.mix_permitted

end Crypto.BlsXmd.RISCV64
