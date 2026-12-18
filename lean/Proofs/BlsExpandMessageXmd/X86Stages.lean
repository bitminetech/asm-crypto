import Proofs.BlsExpandMessageXmd.X86Gate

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

structure Readable (c : Context) (s : Cpu) : Prop where
  live : s.ms = none
  length : Granted c.auth (rd (s.regs.get .rdx))
  message : Granted c.auth (rd (s.regs.get .rdi+16#64))
  tag : Granted c.auth (rd (s.regs.get .rsi+16#64))
  scratch : Granted c.auth (rd (s.regs.get .rcx))
  output : Granted c.auth (rd (s.regs.get .r8))

structure Kept (s t : Cpu) : Prop where
  live : t.ms = none
  mem : t.mem = s.mem
  reg : ∀ r, r ≠ .rax → r ≠ .r15 → t.regs.get r = s.regs.get r


theorem length_run (h : Readable c s) (k : Kept s t) (pc : t.rip = addr (target c) 14)
    (loaded : Ready c t) :
    Path c t (lengthTrace (target c) s) (lengthState t) ∧ Kept s (lengthState t) ∧
      (lengthState t).rip = addr (target c) (if maxLength < (len s).toNat then 78 else 26) ∧
      (lengthState t).regs.get .r15 = len s := by
  have can : canonical (t.rip+64#64) = true := by
    rw [pc,addr,BitVec.add_assoc];exact canonical_at loaded (k := 78) (by decide)
  have run := length_step k.live can
  have obs := length_events k.live
  have same : lengthRows t = lengthRows s := by simp only [lengthRows,k.reg .rdx (by decide) (by decide)]
  rw [same] at obs
  have result := loaded.recorded checked_checkLength_14 pc
    (by rw [run];exact k.live) obs (by simp [lengthRows,h.length])
  rw [run,pc] at result
  refine ⟨result,⟨k.live,k.mem,?_⟩,?_,?_⟩
  · intro r ha hb
    simp only [lengthState,Regs.get_set_ne _ _ _ _ hb.symm,k.reg r ha hb]
  · simp only [lengthState,pc,
    show len t = len s by rw [len,len,k.mem,k.reg .rdx (by decide) (by decide)]]
    split <;> rw [addr,BitVec.add_assoc] <;> rfl
  · simp only [lengthState,Regs.get_set_same,
    show len t = len s by rw [len,len,k.mem,k.reg .rdx (by decide) (by decide)]]

theorem counts_run (h : Readable c s) (k : Kept s t) (pc : t.rip = addr (target c) 26)
    (loaded : Ready c t) (n : t.regs.get .r15 = len s) :
    Path c t (countsTrace (target c) s) (countsState t) ∧ Kept s (countsState t) ∧
      (countsState t).rip = addr (target c) (if (msg s+dst s).toNat < (dst s).toNat then 98 else 36) ∧
      (countsState t).regs.get .r15 = len s ∧ (countsState t).regs.get .rax = msg s+dst s := by
  have can : canonical (t.rip+72#64) = true := by
    rw [pc,addr,BitVec.add_assoc];exact canonical_at loaded (k := 98) (by decide)
  have run := counts_step k.live can
  have obs := counts_events k.live
  have same : countsRows t = countsRows s := by simp only [countsRows,k.reg .rdi (by decide) (by decide),k.reg .rsi (by decide) (by decide)]
  rw [same] at obs
  have result := loaded.recorded checked_checkInputs_26 pc
    (by rw [run];exact k.live) obs (by simp [countsRows,h.message,h.tag])
  rw [run,pc] at result
  refine ⟨result,⟨k.live,k.mem,?_⟩,?_,?_,?_⟩
  · intro r ha hb
    simp only [countsState,Regs.get_set_ne _ _ _ _ ha.symm,k.reg r ha hb]
  · simp only [countsState,pc,
    show msg t = msg s by rw [msg,msg,k.mem,k.reg .rdi (by decide) (by decide)],
    show dst t = dst s by rw [dst,dst,k.mem,k.reg .rsi (by decide) (by decide)]]
    split <;> rw [addr,BitVec.add_assoc] <;> rfl
  · simp (config := {decide := true}) [countsState,Regs.get_set_ne,n]
  · simp only [countsState,Regs.get_set_same,
    show msg t = msg s by rw [msg,msg,k.mem,k.reg .rdi (by decide) (by decide)],
    show dst t = dst s by rw [dst,dst,k.mem,k.reg .rsi (by decide) (by decide)]]

theorem fixed_run (_h : Readable c s) (k : Kept s t) (pc : t.rip = addr (target c) 36)
    (loaded : Ready c t) (n : t.regs.get .r15 = len s)
    (x : t.regs.get .rax = msg s+dst s) :
    Path c t (fixedTrace (target c) s) (fixedState t) ∧ Kept s (fixedState t) ∧
      (fixedState t).rip = addr (target c) (if (msg s+dst s+4096#64).toNat < 4096 then 98 else 44) ∧
      (fixedState t).regs.get .r15 = len s ∧ (fixedState t).regs.get .rax = msg s+dst s+4096#64 := by
  have can : canonical (t.rip+62#64) = true := by
    rw [pc,addr,BitVec.add_assoc];exact canonical_at loaded (k := 98) (by decide)
  have run := fixed_step k.live can
  have obs := fixed_events k.live
  have same : fixedRows t = fixedRows s := by rfl
  rw [same] at obs
  have result := loaded.recorded checked_checkFixed_36 pc
    (by rw [run];exact k.live) obs (by simp [fixedRows])
  rw [run,pc] at result
  refine ⟨result,⟨k.live,k.mem,?_⟩,?_,?_,?_⟩
  · intro r ha hb
    simp only [fixedState,Regs.get_set_ne _ _ _ _ ha.symm,k.reg r ha hb]
  · simp only [fixedState,pc,
    x]
    split <;> rw [addr,BitVec.add_assoc] <;> rfl
  · simp (config := {decide := true}) [fixedState,Regs.get_set_ne,n]
  · simp only [fixedState,Regs.get_set_same,x]

theorem scratch_run (h : Readable c s) (k : Kept s t) (pc : t.rip = addr (target c) 44)
    (loaded : Ready c t) (n : t.regs.get .r15 = len s)
    (x : t.regs.get .rax = msg s+dst s+4096#64) :
    Path c t (scratchTrace (target c) s) (scratchState t) ∧ Kept s (scratchState t) ∧
      (scratchState t).rip = addr (target c) (if (work s).toNat < (msg s+dst s+4096#64).toNat then 98 else 49) ∧
      (scratchState t).regs.get .r15 = len s := by
  have can : canonical (t.rip+54#64) = true := by
    rw [pc,addr,BitVec.add_assoc];exact canonical_at loaded (k := 98) (by decide)
  have run := scratch_step k.live can
  have obs := scratch_events k.live
  have same : scratchRows t = scratchRows s := by simp only [scratchRows,k.reg .rcx (by decide) (by decide)]
  rw [same] at obs
  have result := loaded.recorded checked_checkWork_44 pc
    (by rw [run];exact k.live) obs (by simp [scratchRows,h.scratch])
  rw [run,pc] at result
  refine ⟨result,⟨k.live,k.mem,?_⟩,?_,?_⟩
  · exact k.reg
  · simp only [scratchState,pc,
    show work t = work s by rw [work,work,k.mem,k.reg .rcx (by decide) (by decide)],
    x]
    split <;> rw [addr,BitVec.add_assoc] <;> rfl
  · exact n

theorem output_run (h : Readable c s) (k : Kept s t) (pc : t.rip = addr (target c) 49)
    (loaded : Ready c t) (n : t.regs.get .r15 = len s) :
    Path c t (outputTrace (target c) s) (outputState t) ∧ Kept s (outputState t) ∧
      (outputState t).rip = addr (target c) (if (outSize s).toNat < (len s+24#64).toNat then 98 else 58) := by
  have can : canonical (t.rip+49#64) = true := by
    rw [pc,addr,BitVec.add_assoc];exact canonical_at loaded (k := 98) (by decide)
  have run := output_step k.live can
  have obs := output_events k.live
  have same : outputRows t = outputRows s := by simp only [outputRows,k.reg .r8 (by decide) (by decide)]
  rw [same] at obs
  have result := loaded.recorded checked_checkUniform_49 pc
    (by rw [run];exact k.live) obs (by simp [outputRows,h.output])
  rw [run,pc] at result
  refine ⟨result,⟨k.live,k.mem,?_⟩,?_⟩
  · intro r ha hb
    simp only [outputState,Regs.get_set_ne _ _ _ _ ha.symm,k.reg r ha hb]
  · simp only [outputState,pc,
    show outSize t = outSize s by rw [outSize,outSize,k.mem,k.reg .r8 (by decide) (by decide)],
    n]
    split <;> rw [addr,BitVec.add_assoc] <;> rfl

#print axioms length_run
#print axioms counts_run
#print axioms fixed_run
#print axioms scratch_run
#print axioms output_run

end Crypto.BlsExpandMessageXmd.X86_64
