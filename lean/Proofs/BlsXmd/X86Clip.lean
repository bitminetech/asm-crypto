import Proofs.BlsXmd.X86Operations
import Proofs.BlsXmd.X86Frame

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

def used (s : Cpu) := s.mem.readSize .q (s.regs.get .rsp + 8#64)
def leftBytes (s : Cpu) := s.regs.get .r12 - used s
def portion (s : Cpu) := if 32 < (leftBytes s).toNat then 32#64 else leftBytes s

def sized (s : Cpu) : Cpu :=
  let f := Flags.sub .q (s.regs.get .r12) (used s) s.flags
  {s with regs := ((s.regs.set .rcx (s.regs.get .r12)).set .rcx (leftBytes s)).set .rax 32#64
          flags := Flags.sub .q (leftBytes s) 32#64 f
          rip := s.rip + 16#64}

def selected (s : Cpu) : Cpu :=
  {sized s with regs := (sized s).regs.set .rcx (portion s)
                rip := s.rip + 20#64}

def clipped (s : Cpu) : Cpu :=
  let t := selected s
  {t with regs := ((t.regs.set .rdi (used s)).set .rdi (used s + s.regs.get .r14)).set .rsi
            (s.regs.get .r13 + 32#64)
          flags := Flags.add .q (used s) (portion s) (Flags.add .q (used s) (s.regs.get .r14) t.flags)
          mem := s.mem.writeSize .q (s.regs.get .rsp + 8#64) (used s + portion s)
          rip := s.rip + 37#64}

def measureRows (sp : Val) : Rows := [[],[rd (sp+8#64)],[],[]]
def publishRows (sp : Val) : Rows := [[rd (sp+8#64)],[],[],[rd (sp+8#64),wr (sp+8#64)]]

theorem sized_run (live : s.ms = none) : X86.run remaining s = sized s := by
  simp (disch := exact live) only [remaining,X86.run,List.foldl_cons,List.foldl_nil,
    move_q,subRM,move_imm_d,cmpRR]
  simp (config := {decide := true}) [sized,used,leftBytes,Regs.get_set_ne,BitVec.add_assoc]

theorem sized_events (live : s.ms = none) :
    rangeEvents remaining s = record s.rip remaining (measureRows (s.regs.get .rsp)) := by
  simp (disch := exact live) only [remaining,rangeEvents,record,measureRows,move_q,subRM,move_imm_d]
  simp (config := {decide := true}) [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

theorem above (x y : Val) (f : Flags) :
    Cc.a.eval (Flags.sub .q x y f) = decide (y.toNat < x.toNat) := by
  apply Bool.eq_iff_iff.mpr
  have zero : x - y = 0#64 ↔ x = y := by bv_omega
  simp [Cc.eval,Flags.sub,Flags.subCF,Flags.fromResult,Flags.subResult,Value.isZero,
    Value.uval,Value.trunc_q,zero]
  have inj : x = y ↔ x.toNat = y.toNat := ⟨congrArg BitVec.toNat,BitVec.eq_of_toNat_eq⟩
  rw [inj]
  omega

theorem select_effect (live : s.ms = none) : X86.step selectCount (sized s) = selected s := by
  rw [select_run (sized s) live]
  simp (config := {decide := true}) [selected,sized,above,portion,Regs.get_set_ne,BitVec.add_assoc]

theorem clipped_run (live : s.ms = none) : X86.run outputArgs (selected s) = clipped s := by
  have ok : (selected s).ms = none := live
  simp (disch := exact ok) only [outputArgs,X86.run,List.foldl_cons,List.foldl_nil,
    readQ,addRR,lea_q,addMR]
  simp (config := {decide := true}) [clipped,selected,sized,used,Regs.get_set_ne,BitVec.add_assoc]

theorem clipped_events (live : s.ms = none) :
    rangeEvents outputArgs s = record s.rip outputArgs (publishRows (s.regs.get .rsp)) := by
  simp (disch := exact live) only [outputArgs,rangeEvents,record,publishRows,readQ,addRR,lea_q]
  simp (config := {decide := true}) [rd,wr,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,
    Regs.get_set_ne,Size.bytes]

theorem Hashed.usedEq (h : Hashed p s i) : used s = BitVec.ofNat 64 (written p.n i) := by
  rw [used,h.stable.stack];exact h.counters.position

theorem Hashed.amountEq (h : Hashed p s i) : portion s = BitVec.ofNat 64 (amount p.n i) := by
  have atMost : written p.n i ≤ p.n := Nat.min_le_left _ _
  have pos := position p.n i h.active
  have valid := p.length
  unfold maxLength at valid
  have rem : leftBytes s = BitVec.ofNat 64 (p.n-32* i) := by
    rw [leftBytes,h.stable.len,h.usedEq,BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) atMost,pos]
  rw [portion,rem,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),amount]
  split
  next lt => rw [Nat.min_eq_right (by omega)]
  next ge => rw [Nat.min_eq_left (by omega)]

#print axioms sized_run
#print axioms sized_events
#print axioms above
#print axioms select_effect
#print axioms clipped_run
#print axioms clipped_events
#print axioms Hashed.usedEq
#print axioms Hashed.amountEq

end Crypto.BlsXmd.X86_64
