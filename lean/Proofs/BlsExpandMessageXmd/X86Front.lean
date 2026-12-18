import Proofs.BlsExpandMessageXmd.X86Request
import Proofs.BlsExpandMessageXmd.X86Path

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

def front (s : Cpu) := enteredCaller s 8#64 4

theorem front_reg (s : Cpu) (r : GPR) (ne : r ≠ .rsp) : (front s).regs.get r = s.regs.get r := by
  rw [front,(entered_caller_state _ _ _).2.2.1,Regs.get_set_ne _ _ _ _ ne.symm]

theorem front_sp (s : Cpu) : (front s).regs.get .rsp = stack s := by
  rw [front,(entered_caller_state _ _ _).2.2.1,Regs.get_set_same];rfl

theorem Source.fit {base : Val} (x : Source c s base) : 24 ≤ x.extent := by
  obtain ⟨a,_,b,_⟩ := x.layout
  have size := x.accessible
  omega

variable (r : Request c s)
include r

theorem Request.saved {z : Region} (sep : z.Disjoint (slots s)) :
    Same (byteView s.mem) (byteView (front s).mem) z := by
  rw [front,entered_mem]
  intro q hit
  have outside := caller_outside_delta _ r.slotsValid q (fun h => sep q ⟨hit,h⟩)
  apply saved_away
  simpa [slots,regionSlice,savedRegion] using outside

theorem Request.save_run (loaded : Ready c s) :
    Path c s (record (target c) enterOuter (saveRows (savedBase s))) (front s) := by
  have pc : s.rip = addr (target c) 0 := by rw [r.pc];simp [addr]
  have run := r.stackAuth.save loaded checked_enterOuter_0 pc r.live
  rw [r.pc] at run;exact run

theorem Request.readable : Readable c (front s) := by
  have m := Context.read (r := r.message.region) (fun q h => .inl (r.message.held q h))
    r.message.valid (off := 16) (n := 8) r.message.fit
  have d := Context.read (r := r.tag.region) (fun q h => .inl (r.tag.held q h))
    r.tag.valid (off := 16) (n := 8) r.tag.fit
  have n := Context.read (r := lengthRegion s) (fun q h => .inl (r.lengthHeld q h))
    r.lengthValid (off := 0) (n := 8) (by change 0+8 ≤ 8;decide)
  have w := Context.read (r := r.scratch.region) (fun q h => .inr (r.scratch.held q h))
    r.scratch.valid (off := 0) (n := 8) r.scratch.header
  have u := Context.read (r := r.uniform.region) (fun q h => .inr (r.uniform.held q h))
    r.uniform.valid (off := 0) (n := 8) r.uniform.header
  simp only [addr,BitVec.add_zero] at n w u
  refine ⟨(entered_caller_state _ _ _).1.trans r.live,?_,?_,?_,?_,?_⟩
  all_goals rw [front_reg _ _ (by decide)]
  · exact n
  · exact m
  · exact d
  · exact w
  · exact u

theorem Request.kept_length : len (front s) = len s := by
  have eq := (r.saved (r.separate r.lengthHeld r.stackAuth.slots)).word r.lengthValid 0
    (by change 0+8 ≤ 8;decide)
  simp only [addr,lengthRegion,BitVec.add_zero] at eq
  rw [len,len,front_reg _ _ (by decide),byteView_read64,byteView_read64]
  exact eq

theorem Request.kept_size : outSize (front s) = outSize s := by
  have eq := (r.stackAuth.away (r := r.uniform.region) (fun q h => r.ownOutput q h.symm)).word
    r.uniform.valid 0 r.uniform.header
  simp only [addr,BitVec.add_zero] at eq
  rw [outSize,outSize,front_reg _ _ (by decide),byteView_read64,byteView_read64,front,entered_mem]
  exact eq

theorem Request.route_eq : route (front s) = route s := by
  have m := (r.saved (r.separate (a := r.message.region) r.message.held r.stackAuth.slots)).word
    r.message.valid 16 r.message.fit
  have d := (r.saved (r.separate (a := r.tag.region) r.tag.held r.stackAuth.slots)).word
    r.tag.valid 16 r.tag.fit
  have w := (r.stackAuth.away (r := r.scratch.region) (fun q h => r.ownWork q h.symm)).word
    r.scratch.valid 0 r.scratch.header
  simp only [addr,BitVec.add_zero] at w
  rw [route,route,r.kept_length,r.kept_size]
  simp (config := {decide := true}) only [msg,dst,work,front_reg,byteView_read64]
  rw [← entered_mem s 8#64] at w
  exact congrArg₂ (fun pair cap => path pair.1 pair.2 (len s) cap (outSize s))
    (congrArg₂ Prod.mk m d) w

def headLog (c : Context) (s : Cpu) :=
  record (target c) enterOuter (saveRows (savedBase s)) ++ gateTrace (target c) s (route s)

omit r in
theorem front_trace (base : Val) (s : Cpu) (route : Route) :
    gateTrace base (front s) route = gateTrace base s route := by
  cases route <;> simp (config := {decide := true}) only [gateTrace,lengthTrace,countsTrace,fixedTrace,
    scratchTrace,outputTrace,lengthRows,countsRows,fixedRows,scratchRows,outputRows,front_reg]

theorem Request.head (loaded : Ready c s) :
    ∃ t, Path c s (headLog c s) t ∧ Kept (front s) t ∧
      t.rip = addr (target c) (destination (route s)) := by
  have first := r.save_run loaded
  have pc : (front s).rip = addr (target c) 14 := by
    rw [front,(entered_caller_state _ _ _).2.1,r.pc];rfl
  obtain ⟨t,tail,k,pos⟩ := gate_run r.readable pc (loaded.keep first)
  rw [r.route_eq,front_trace] at tail
  rw [r.route_eq] at pos
  exact ⟨_,first.append tail,k,pos⟩

#print axioms front_reg
#print axioms front_sp
#print axioms Source.fit
#print axioms Request.saved
#print axioms Request.save_run
#print axioms Request.readable
#print axioms Request.kept_length
#print axioms Request.kept_size
#print axioms Request.route_eq
#print axioms front_trace
#print axioms Request.head

end Crypto.BlsExpandMessageXmd.X86_64
