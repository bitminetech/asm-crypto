import Proofs.BlsExpandMessageXmd.X86Front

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

structure Sent (c : Context) (s t : Cpu) : Prop where
  pc : t.rip = c.base
  live : t.ms = none
  direction : t.flags.df = false
  sp : t.regs.get .rsp = stack s - 8#64
  args : ∀ r, r ≠ .rsp → r ≠ .rax → r ≠ .r15 → t.regs.get r = s.regs.get r
  ret : link t = addr (target c) 63
  store : Writes (byteView (front s).mem) (byteView t.mem) (addr (inner s).base 72) 8

def jumpLog (c : Context) (s : Cpu) : List Event :=
  [(addr (target c) 58,jumpWorker,[wr (stack s - 8#64)])]

theorem Kept.stack (k : Kept (front s) t) : t.regs.get .rsp = stack s :=
  (k.reg _ (by decide) (by decide)).trans (front_sp s)

theorem Request.send (r : Request c s) (k : Kept (front s) t)
    (pc : t.rip = addr (target c) 58) (ready : Ready c t) (code : Loaded c t)
    (df : t.flags.df = false) :
    Path c t (jumpLog c s) (jump c.base t) ∧ Sent c s (jump c.base t) := by
  have slot : t.regs.get .rsp - 8#64 = addr (inner s).base 72 := by
    change t.regs.get .rsp - 8#64 = stack s - 80#64 + 72#64
    rw [k.stack];bv_omega
  have dest : t.rip + 5#64 + (-6399#64) = c.base := by
    change t.rip + 5#64 + (-6399#64) = _
    rw [pc,addr,target,start];simp [BitVec.add_assoc]
  have can := code.canonical (k := 0) (by decide)
  simp [addr] at can
  have edgePath := ready.jump checked_jumpWorker_58 (by decide) pc k.live dest can
    (by rw [slot];exact Context.write r.innerHeld r.innerValid (by change _ ≤ 80;decide))
  have ran : Path c t (jumpLog c s) (jump c.base t) := by
    rw [edge,pc,k.stack] at edgePath
    exact edgePath
  obtain ⟨sp,args,mem,rip,live⟩ := call_registers c.base t
  refine ⟨ran,rip,live.trans k.live,ran.df.trans df,sp.trans (by rw [k.stack]),?_,?_,?_⟩
  · intro reg a b d
    rw [args _ a,k.reg _ b d,front_reg _ _ a]
  · rw [link,return_slot,pc,addr,BitVec.add_assoc];rfl
  · rw [mem,slot,k.mem,byteView_write64];exact Writes.word _ _ _

theorem Sent.saved (h : Sent c s t) :
    savedRegion t = regionSlice (inner s) 24 56 := by
  have eq : savedBase t = addr (inner s).base 24 := by
    change t.regs.get .rsp - 48#64 = stack s - 80#64 + 24#64
    rw [h.sp];bv_omega
  rw [savedRegion,eq];rfl

theorem Sent.callee (h : Sent c s t) (r : Request c s) (code : Ready c s) : Stack c t := by
  have valid : (savedRegion t).Valid := by
    rw [h.saved]
    exact regionSlice_valid _ _ _ r.innerValid (by change 24+56 ≤ 80;decide)
  have held : ∀ q, (savedRegion t).Contains q → c.sc.exclusive q := by
    rw [h.saved]
    exact fun q hq => r.innerHeld q (regionSlice_inside _ _ _ r.innerValid (by change 24+56 ≤ 80;decide) q hq)
  refine ⟨valid,fun q a => .inr (held q a),fun q a => held q ?_,?_⟩
  · exact regionSlice_inside _ _ _ valid (by change 0+48 ≤ 56;decide) q a
  · rw [h.ret];exact canonical_at code (by decide)

theorem Sent.kept (h : Sent c s t) (r : Request c s) {z : Region} (sep : z.Disjoint (inner s)) :
    Same (byteView (front s).mem) (byteView t.mem) z :=
  h.store.apart r.innerValid (by change 72+8 ≤ 80;decide) sep

#print axioms Kept.stack
#print axioms Request.send
#print axioms Sent.saved
#print axioms Sent.callee
#print axioms Sent.kept

end Crypto.BlsExpandMessageXmd.X86_64
