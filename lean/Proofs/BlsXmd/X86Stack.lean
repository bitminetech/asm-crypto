import Proofs.BlsXmd.X86Input
import Proofs.Poly1305.X86CallerFrame
import Proofs.BlsXmd.X86HashReturn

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

def savedRegion (s : Cpu) : Region := ⟨savedBase s,56⟩
def link (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp)

def saveRows (b : Val) : Rows :=
  [[wr (addr b 40)],[wr (addr b 32)],[wr (addr b 24)],[wr (addr b 16)],[wr (addr b 8)],[wr (addr b 0)],[]]

def loadRows (b : Val) : Rows :=
  [[],[rd (addr b 0)],[rd (addr b 8)],[rd (addr b 16)],[rd (addr b 24)],[rd (addr b 32)],
    [rd (addr b 40)],[rd (addr b 48)]]

theorem push_reg (s : Cpu) (reg : GPR) (n : Nat) (live : s.ms = none) :
    X86.step ⟨.push .q (.reg reg),n⟩ s = saveRegister s (reg,n) := by
  rw [step_push_reg _ _ live]
  simp [saveRegister,Cpu.getReg,Size.bytes]

theorem save_events (live : s.ms = none) (bytes : Val) :
    rangeEvents (callerEnter bytes 4) s =
      record s.rip (callerEnter bytes 4) (saveRows (savedBase s)) := by
  simp (disch := exact live) only [callerEnter,saveSlots,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,rangeEvents,record,saveRows,push_reg,saveRegister]
  simp [localAccesses,dataAccesses,operandAccess,wr,addr,savedBase,BitVec.sub_sub]
  all_goals bv_omega

theorem load_events (live : s.ms = none) (bytes : Val) :
    rangeEvents (returnCode bytes 4) s =
      record s.rip (returnCode bytes 4) (loadRows (s.regs.get .rsp+bytes)) := by
  simp (disch := exact live) only [returnCode,returnSlots,List.map_cons,List.map_nil,List.cons_append,
    List.nil_append,rangeEvents,record,loadRows,release_step,pop_step,restoreSlot,releaseFrame]
  simp (config := {decide := true}) [popInstruction,localAccesses,
    dataAccesses,operandAccess,rd,addr,Regs.get_set_ne,BitVec.add_assoc]

structure Stack (c : Context) (s : Cpu) : Prop where
  valid : (savedRegion s).Valid
  held : ∀ q, (savedRegion s).Contains q → c.sc.protected q
  slots : ∀ q, (regionSlice (savedRegion s) 0 48).Contains q → c.sc.exclusive q
  target : canonical (link s) = true

theorem Stack.write (h : Stack c s) {k : Nat} (bound : k+8 ≤ 48) :
    Granted c.auth (wr (addr (savedBase s) k)) := by
  have w := Context.write h.slots
    (regionSlice_valid _ _ _ h.valid (by change 0+48 ≤ 56;decide)) (off := k) (n := 8) bound
  simpa [wr,regionSlice,savedRegion,addr] using w

theorem Stack.read (h : Stack c s) {k : Nat} (bound : k+8 ≤ 56) :
    Granted c.auth (rd (addr (savedBase s) k)) :=
  Context.read (r := savedRegion s) h.held h.valid bound

theorem Stack.save (h : Stack c s) (code : Placed c j s)
    (check : checkSequence (part c j) off (callerEnter bytes 4) = true)
    (pc : s.rip = addr (start c j) off) (live : s.ms = none) :
    Path c s (record s.rip (callerEnter bytes 4) (saveRows (savedBase s))) (enteredCaller s bytes 4) := by
  have run : X86.run (callerEnter bytes 4) s = enteredCaller s bytes 4 := caller_enter_execution _ _ _ live
  rw [← run]
  refine code.recorded check pc (by rw [run,(entered_caller_state _ _ _).1,live]) (save_events live _) ?_
  intro d hit
  simp [saveRows] at hit
  rcases hit with rfl|rfl|rfl|rfl|rfl|rfl <;> exact h.write (by decide)

#print axioms push_reg
#print axioms save_events
#print axioms load_events
#print axioms Stack.write
#print axioms Stack.read
#print axioms Stack.save

end Crypto.BlsXmd.X86_64
