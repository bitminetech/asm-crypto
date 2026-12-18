import Proofs.BlsExpandMessageXmd.X86Stages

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

def destination : Route → Nat
  | .length => 78
  | .expand => 58
  | _ => 98

def gateTrace (base : Val) (s : Cpu) : Route → List Event
  | .length => lengthTrace base s
  | .counts => lengthTrace base s ++ countsTrace base s
  | .fixed => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s
  | .scratch => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s ++ scratchTrace base s
  | .output => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s ++ scratchTrace base s ++ outputTrace base s
  | .expand => lengthTrace base s ++ countsTrace base s ++ fixedTrace base s ++ scratchTrace base s ++ outputTrace base s

theorem gate_length (base : Val) (s : Cpu) (k : Route) : (gateTrace base s k).length ≤ 13 := by
  cases k <;> simp [gateTrace,lengthTrace,countsTrace,fixedTrace,scratchTrace,outputTrace,
    record_length,lengthRows,countsRows,fixedRows,scratchRows,outputRows,checkLength,checkInputs,
    checkFixed,checkWork,checkUniform]

theorem gate_run (h : Readable c s) (pc : s.rip = addr (target c) 14) (loaded : Ready c s) :
    ∃ t, Path c s (gateTrace (target c) s (route s)) t ∧ Kept s t ∧
      t.rip = addr (target c) (destination (route s)) := by
  unfold route path
  have k0 : Kept s s := ⟨h.live,rfl,fun _ _ _ => rfl⟩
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
  rw [show 4096#64 = (4096 : Val) from rfl] at pos3
  have trace3 := trace2.append run3
  by_cases b3 : (msg s+dst s+4096).toNat < 4096
  · rw [if_pos b3]
    rw [if_pos b3] at pos3
    exact ⟨_,trace3,k3,pos3⟩
  rw [if_neg b3] at pos3 ⊢
  obtain ⟨run4,k4,pos4,n4⟩ := scratch_run h k3 pos3 (loaded.keep trace3) n3 x3
  rw [show 4096#64 = (4096 : Val) from rfl] at pos4
  have trace4 := trace3.append run4
  by_cases b4 : (work s).toNat < (msg s+dst s+4096).toNat
  · rw [if_pos b4]
    rw [if_pos b4] at pos4
    exact ⟨_,trace4,k4,pos4⟩
  rw [if_neg b4] at pos4 ⊢
  obtain ⟨run5,k5,pos5⟩ := output_run h k4 pos4 (loaded.keep trace4) n4
  rw [show 24#64 = (24 : Val) from rfl] at pos5
  have trace5 := trace4.append run5
  by_cases b5 : (outSize s).toNat < (len s+24).toNat
  · rw [if_pos b5]
    rw [if_pos b5] at pos5
    exact ⟨_,trace5,k5,pos5⟩
  rw [if_neg b5] at pos5 ⊢
  exact ⟨_,trace5,k5,pos5⟩

#print axioms gate_length
#print axioms gate_run

end Crypto.BlsExpandMessageXmd.X86_64
