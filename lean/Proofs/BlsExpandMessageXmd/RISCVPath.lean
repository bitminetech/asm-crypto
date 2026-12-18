import Proofs.BlsExpandMessageXmd.RISCVStages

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


def destination : Route → Nat
  | .length => 116
  | .expand => 82
  | _ => 148

def gateTrace (base : Addr) (s : CPU) : Route → Events
  | .length => lengthTrace base s
  | .counts => lengthTrace base s ++ countsTrace base s
  | .fixed => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s
  | .scratch => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s ++ scratchTrace base s
  | .output => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s ++ scratchTrace base s ++ outputTrace base s
  | .expand => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s ++ scratchTrace base s ++ outputTrace base s

theorem gate_length (base : Addr) (s : CPU) (k : Route) : (gateTrace base s k).length ≤ 16 := by
  cases k <;> simp [gateTrace,lengthTrace,countsTrace,fixedTrace,scratchTrace,outputTrace]

theorem gate_run (h : Readable s) (pc : s.pc = addr (target c) 28) (loaded : Ready c s) :
    ∃ t, Local c s (gateTrace (target c) s (route s)) t ∧ Kept s t ∧
      t.pc = addr (target c) (destination (route s)) := by
  unfold route path
  have k0 : Kept s s := ⟨rfl,fun _ _ _ _ => rfl⟩
  obtain ⟨run1,k1,pos1,n1⟩ := length_run h k0 pc loaded
  have trace1 := run1
  by_cases b1 : maxLength < (len s).toNat
  · rw [if_pos b1]
    rw [if_pos b1] at pos1
    exact ⟨_,trace1,k1,pos1⟩
  rw [if_neg b1] at pos1 ⊢
  obtain ⟨run2,k2,pos2,n2,x2⟩ := counts_run h k1 pos1 (loaded.keep trace1) n1
  have trace2 := trace1.append run2
  by_cases b2 : (msg s+dst s).toNat < (dst s).toNat
  · rw [if_pos b2]
    rw [if_pos b2] at pos2
    exact ⟨_,trace2,k2,pos2⟩
  rw [if_neg b2] at pos2 ⊢
  obtain ⟨run3,k3,pos3,n3,x3⟩ := fixed_run h k2 pos2 (loaded.keep trace2) n2 x2
  have trace3 := trace2.append run3
  by_cases b3 : (msg s+dst s+4096).toNat < 4096
  · rw [if_pos b3]
    rw [if_pos b3] at pos3
    exact ⟨_,trace3,k3,pos3⟩
  rw [if_neg b3] at pos3 ⊢
  obtain ⟨run4,k4,pos4,n4⟩ := scratch_run h k3 pos3 (loaded.keep trace3) n3 x3
  have trace4 := trace3.append run4
  by_cases b4 : (work s).toNat < (msg s+dst s+4096).toNat
  · rw [if_pos b4]
    rw [if_pos b4] at pos4
    exact ⟨_,trace4,k4,pos4⟩
  rw [if_neg b4] at pos4 ⊢
  obtain ⟨run5,k5,pos5⟩ := output_run h k4 pos4 (loaded.keep trace4) n4
  have trace5 := trace4.append run5
  by_cases b5 : (outSize s).toNat < (len s+24).toNat
  · rw [if_pos b5]
    rw [if_pos b5] at pos5
    exact ⟨_,trace5,k5,pos5⟩
  rw [if_neg b5] at pos5 ⊢
  exact ⟨_,trace5,k5,pos5⟩

#print axioms gate_length
#print axioms gate_run

end Crypto.BlsExpandMessageXmd.RISCV64
