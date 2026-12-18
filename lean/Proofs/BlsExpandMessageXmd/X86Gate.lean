import Proofs.BlsXmd.X86Equal
import Proofs.BlsXmd.Capacity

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

abbrev Route := Crypto.BlsXmd.Path
def target (c : Context) := start c true
abbrev Ready (c : Context) := Placed c true

def len (s : Cpu) := s.mem.readSize .q (s.regs.get .rdx)
def msg (s : Cpu) := s.mem.readSize .q (s.regs.get .rdi+16#64)
def dst (s : Cpu) := s.mem.readSize .q (s.regs.get .rsi+16#64)
def work (s : Cpu) := s.mem.readSize .q (s.regs.get .rcx)
def outSize (s : Cpu) := s.mem.readSize .q (s.regs.get .r8)

def route (s : Cpu) := path (msg s) (dst s) (len s) (work s) (outSize s)

theorem route_code (s : Cpu) :
    (route s).code = status (msg s).toNat (dst s).toNat (len s).toNat (work s).toNat (outSize s).toNat :=
  path_status _ _ _ _ _

theorem route_success (s : Cpu) : route s = .expand ↔
    (len s).toNat ≤ maxLength ∧ required (msg s).toNat (dst s).toNat ≤ (work s).toNat ∧
    24 + (len s).toNat ≤ (outSize s).toNat := admitted _ _ _ _ _


theorem added (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.add .q x y f) = decide ((x+y).toNat < y.toNat) := by
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq,carry_right]
  simp [Cc.eval,Flags.add,Flags.addCF,Size.bits,Value.uval,Value.trunc_q]

theorem below (x y : Val) (f : Flags) :
    Cc.b.eval (Flags.sub .q x y f) = decide (x.toNat < y.toNat) := by
  simp [Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]

theorem outer_size : byteLength (chunks .wrapper) = 118 := by
  rw [(chunks_match _).2];decide +kernel

theorem canonical_at (ready : Ready c s) {k : Nat} (within : k < 118) :
    canonical (addr (target c) k) = true :=
  (ready.text.code k (by change k < byteLength (chunks .wrapper);rw [outer_size];exact within)).1

def lengthState (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .r15 (len s)
          flags := Flags.sub .q (len s) 8160#64 s.flags
          rip := if maxLength < (len s).toNat then s.rip+64#64 else s.rip+12#64}

def lengthRows (s : Cpu) : Rows := [[rd (s.regs.get .rdx)],[],[]]
def lengthTrace (base : Val) (s : Cpu) := record (addr base 14) checkLength (lengthRows s)

theorem length_step (live : s.ms = none) (can : canonical (s.rip+64#64) = true) :
    X86.run checkLength s = lengthState s := by
  simp (disch := exact live) only [checkLength,X86.run,List.foldl_cons,List.foldl_nil,readQ,cmpRI]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [lengthState,above,len,maxLength,
    BitVec.add_assoc]

theorem length_events (live : s.ms = none) :
    rangeEvents checkLength s = record s.rip checkLength (lengthRows s) := by
  simp (disch := exact live) only [checkLength,rangeEvents,record,lengthRows,readQ,cmpRI]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Size.bytes]

def countsState (s : Cpu) : Cpu :=
  {s with regs := (s.regs.set .rax (msg s)).set .rax (msg s+dst s)
          flags := Flags.add .q (msg s) (dst s) s.flags
          rip := if (msg s+dst s).toNat < (dst s).toNat then s.rip+72#64 else s.rip+10#64}

def countsRows (s : Cpu) : Rows := [[rd (s.regs.get .rdi+16#64)],[rd (s.regs.get .rsi+16#64)],[]]
def countsTrace (base : Val) (s : Cpu) := record (addr base 26) checkInputs (countsRows s)

theorem counts_step (live : s.ms = none) (can : canonical (s.rip+72#64) = true) :
    X86.run checkInputs s = countsState s := by
  simp (disch := exact live) only [checkInputs,X86.run,List.foldl_cons,List.foldl_nil,readQ,addRM]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [countsState,added,msg,dst,
    Regs.get_set_ne,BitVec.add_assoc]

theorem counts_events (live : s.ms = none) :
    rangeEvents checkInputs s = record s.rip checkInputs (countsRows s) := by
  simp (disch := exact live) only [checkInputs,rangeEvents,record,countsRows,readQ,addRM]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

def fixedState (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax (s.regs.get .rax+4096#64)
          flags := Flags.add .q (s.regs.get .rax) 4096#64 s.flags
          rip := if (s.regs.get .rax+4096#64).toNat < 4096 then s.rip+62#64 else s.rip+8#64}

def fixedRows (_s : Cpu) : Rows := [[],[]]
def fixedTrace (base : Val) (s : Cpu) := record (addr base 36) checkFixed (fixedRows s)

theorem fixed_step (live : s.ms = none) (can : canonical (s.rip+62#64) = true) :
    X86.run checkFixed s = fixedState s := by
  simp (disch := exact live) only [checkFixed,X86.run,List.foldl_cons,List.foldl_nil,addRI]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [fixedState,added,
    BitVec.add_assoc]

theorem fixed_events (live : s.ms = none) :
    rangeEvents checkFixed s = record s.rip checkFixed (fixedRows s) := by
  simp (disch := exact live) only [checkFixed,rangeEvents,record,fixedRows,addRI]
  simp (config := {decide := true}) [localAccesses,dataAccesses,operandAccess
    ]

def scratchState (s : Cpu) : Cpu :=
  {s with flags := Flags.sub .q (work s) (s.regs.get .rax) s.flags
          rip := if (work s).toNat < (s.regs.get .rax).toNat then s.rip+54#64 else s.rip+5#64}

def scratchRows (s : Cpu) : Rows := [[rd (s.regs.get .rcx)],[]]
def scratchTrace (base : Val) (s : Cpu) := record (addr base 44) checkWork (scratchRows s)

theorem scratch_step (live : s.ms = none) (can : canonical (s.rip+54#64) = true) :
    X86.run checkWork s = scratchState s := by
  simp (disch := exact live) only [checkWork,X86.run,List.foldl_cons,List.foldl_nil,cmpMR]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [scratchState,Value.uval,Value.trunc_q,work,
    BitVec.add_assoc]

theorem scratch_events (live : s.ms = none) :
    rangeEvents checkWork s = record s.rip checkWork (scratchRows s) := by
  simp (disch := exact live) only [checkWork,rangeEvents,record,scratchRows,cmpMR]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Size.bytes]

def outputState (s : Cpu) : Cpu :=
  {s with regs := s.regs.set .rax (s.regs.get .r15+24#64)
          flags := Flags.sub .q (outSize s) (s.regs.get .r15+24#64) s.flags
          rip := if (outSize s).toNat < (s.regs.get .r15+24#64).toNat then s.rip+49#64 else s.rip+9#64}

def outputRows (s : Cpu) : Rows := [[],[rd (s.regs.get .r8)],[]]
def outputTrace (base : Val) (s : Cpu) := record (addr base 49) checkUniform (outputRows s)

theorem output_step (live : s.ms = none) (can : canonical (s.rip+49#64) = true) :
    X86.run checkUniform s = outputState s := by
  simp (disch := exact live) only [checkUniform,X86.run,List.foldl_cons,List.foldl_nil,lea_q,cmpMR]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp (config := {decide := true}) [outputState,Value.uval,Value.trunc_q,outSize,
    Regs.get_set_ne,BitVec.add_assoc]

theorem output_events (live : s.ms = none) :
    rangeEvents checkUniform s = record s.rip checkUniform (outputRows s) := by
  simp (disch := exact live) only [checkUniform,rangeEvents,record,outputRows,lea_q,cmpMR]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

#print axioms route_code
#print axioms route_success
#print axioms added
#print axioms below
#print axioms outer_size
#print axioms canonical_at
#print axioms length_step
#print axioms length_events
#print axioms counts_step
#print axioms counts_events
#print axioms fixed_step
#print axioms fixed_events
#print axioms scratch_step
#print axioms scratch_events
#print axioms output_step
#print axioms output_events

end Crypto.BlsExpandMessageXmd.X86_64
