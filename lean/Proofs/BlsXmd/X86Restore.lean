import Proofs.BlsXmd.X86Stack

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3600000
namespace Crypto.BlsXmd.X86_64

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

variable {p : Plan c} {q : Plan d} {i k n : Nat}

open Crypto.X86_64 (read64_write64)

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte)
open Crypto.HMACSHA256.X86_64 (rangeEvents_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data zeroBlock withLength length_size triple_frame triple_data trunc_nat)

open Crypto.Reference (ByteList)

open Crypto.BlsXmd.ARM64 (append_byte)
open EthLib.Cryptography.Bls.HashToCurve (oversizeDstPrefix)
variable {msg : Input p p.msg} {dst : Input p p.dst}

open Crypto.HMACSHA256.ARM64 (writeWords_word)

open Crypto.Poly1305.X86_64 (callerEnter callerStack enteredCaller entered_caller_state
  caller_enter_execution caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory
  frame_saved_outside frame_saved_word saveSlots saveRegister returnCode popInstruction
  returnSlots restoreSlot pop_step release_step releaseFrame restoredState restored_stack_and_link
  restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)
variable {bytes : Val}

def saved (s : Cpu) := byteView (pushedMemory s 6)

theorem entered_mem (s : Cpu) (bytes : Val) :
    byteView (enteredCaller s bytes 4).mem = saved s :=
  congrArg byteView (entered_caller_state s bytes 4).2.2.2

theorem saved_away (s : Cpu) (q : Val) (outside : 48 ≤ (q - savedBase s).toNat) :
    (saved s).cells q = (byteView s.mem).cells q := by
  have eq := frame_saved_outside .entry s q outside
  rw [frame_saved_memory] at eq
  exact view_cell eq

theorem Stack.away (h : Stack c s) {r : Region} (sep : r.Disjoint (savedRegion s)) :
    Same (byteView s.mem) (saved s) r := by
  intro q hit
  have d : 56 ≤ (q - savedBase s).toNat := caller_outside_delta _ h.valid q
    (fun a => sep _ ⟨hit,a⟩)
  exact saved_away s q (by omega)

theorem saved_reg (s : Cpu) (i : Fin 6) :
    (saved s).read64 (addr (savedBase s) (savedOffset i)) = s.regs.get (savedReg i) := by
  have eq := frame_saved_word .entry s i
  rw [frame_saved_memory,byteView_read64] at eq
  exact eq

theorem saved_link (s : Cpu) : (saved s).read64 (addr (savedBase s) 48) = link s := by
  have eq : addr (savedBase s) 48 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  rw [link,byteView_read64,← eq]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  apply saved_away
  change 48 ≤ (addr (addr (savedBase s) 48) j.val - savedBase s).toNat
  rw [addr_add,addr,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  omega

structure Returned (s t : Cpu) : Prop where
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp+8#64
  pc : t.rip = link s
  preserved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)

theorem Stack.restore (h : Stack c s) (code : Placed c j t)
    (check : checkSequence (part c j) off (returnCode bytes 4) = true)
    (pc : t.rip = addr (start c j) off) (live : t.ms = none)
    (sp : t.regs.get .rsp + bytes = savedBase s)
    (same : Same (saved s) (byteView t.mem) (savedRegion s)) :
    let u := restoredState t bytes 4
    Path c t (record t.rip (returnCode bytes 4) (loadRows (savedBase s))) u ∧
      Returned s u ∧ u.regs.get .rax = t.regs.get .rax ∧ u.mem = t.mem := by
  have target : t.mem.readSize .q (t.regs.get .rsp + bytes + 48#64) = link s := by
    rw [sp,byteView_read64]
    exact (same.word h.valid 48 (by change 48+8 ≤ 56;decide)).trans (saved_link s)
  have run : X86.run (returnCode bytes 4) t = restoredState t bytes 4 :=
    caller_leave_execution _ _ _ live (by rw [target];exact h.target)
  have seen := load_events live bytes
  rw [sp] at seen
  have path := code.recorded check pc (by rw [run,restored_live,live]) seen (by
    intro d hit
    simp [loadRows] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.read (by decide))
  rw [run] at path
  obtain ⟨stack,ret,mem⟩ := restored_stack_and_link t bytes 4
  refine ⟨path,⟨(restored_live _ _ _).trans live,?_,ret.trans target,?_⟩,restored_status _ _ _,mem⟩
  · rw [stack,sp,savedBase];bv_omega
  · intro i
    rw [restored_register,sp,byteView_read64]
    exact (same.word h.valid (savedOffset i) (by change 8*(5- i.val)+8 ≤ 56;omega)).trans (saved_reg s i)

#print axioms entered_mem
#print axioms saved_away
#print axioms Stack.away
#print axioms saved_reg
#print axioms saved_link
#print axioms Stack.restore

end Crypto.BlsXmd.X86_64
