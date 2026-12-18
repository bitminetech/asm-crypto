import Proofs.BlsXmd.X86Call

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

abbrev Rows := List (List DataAccess)

def record : Val → List Instr → Rows → List Event
  | pc, i::ops, row::rows => (pc,i,row) :: record (pc+BitVec.ofNat 64 i.len) ops rows
  | _, _, _ => []

theorem record_length (pc : Val) (ops : List Instr) (rows : Rows) :
    (record pc ops rows).length = min ops.length rows.length := by
  induction ops generalizing pc rows with
  | nil => simp [record]
  | cons i rest ih =>
    cases rows <;> simp [record,ih]

theorem record_data {rows : Rows} {pc : Val} {d : DataAccess}
    (h : d ∈ (record pc ops rows).flatMap (fun e => e.2.2)) : d ∈ rows.flatten := by
  induction ops generalizing pc rows with
  | nil => simp [record] at h
  | cons i rest ih =>
    cases rows with
    | nil => simp [record] at h
    | cons row rows =>
      simp only [record,List.flatMap_cons,List.mem_append] at h
      rw [List.flatten_cons,List.mem_append]
      exact h.imp_right (fun m => ih m)

theorem Placed.recorded (h : Placed c j s) (check : checkSequence (part c j) off ops = true)
    (pc : s.rip = addr (start c j) off) (live : (X86.run ops s).ms = none)
    {rows : Rows} (seen : rangeEvents ops s = record s.rip ops rows)
    (perm : ∀ d ∈ rows.flatten, Granted c.auth d) :
    Path c s (record s.rip ops rows) (X86.run ops s) := by
  rw [← seen]
  apply h.run check pc live
  intro d hit
  rw [accesses, seen] at hit
  exact perm _ (record_data hit)

def rd (p : Val) : DataAccess := ⟨false,p,8⟩
def wr (p : Val) : DataAccess := ⟨true,p,8⟩
def wb (p : Val) : DataAccess := ⟨true,p,1⟩

theorem Window.read (win : Window c sp w) {n : Nat} (fits : n+8 ≤ w.bytes) :
    Granted c.auth (rd (addr w.base n)) :=
  Context.read (fun p h => .inr (win.workHeld p h)) win.valid fits

theorem Window.write (win : Window c sp w) {n : Nat} (fits : n+8 ≤ w.bytes) :
    Granted c.auth (wr (addr w.base n)) :=
  Context.write win.workHeld win.valid fits

theorem Window.writeByte (win : Window c sp w) {n : Nat} (fits : n+1 ≤ w.bytes) :
    Granted c.auth (wb (addr w.base n)) :=
  Context.write win.workHeld win.valid fits

#print axioms record_length
#print axioms record_data
#print axioms Placed.recorded
#print axioms Window.read
#print axioms Window.write
#print axioms Window.writeByte

end Crypto.BlsXmd.X86_64
