import Proofs.BlsXmd.X86Output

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

def Plan.nextPC (p : Plan c) (i : Nat) :=
  if i+1 < rounds p.n then addr c.base 522 else addr c.base 592

def finishRows (sp : Val) : Rows := [[rd (sp+8#64)],[]]

def Plan.publishLog (p : Plan c) (i : Nat) :=
  p.clipLog ++ p.outputLog i ++ record (addr c.base 515) finished (finishRows p.sp)

def checkedEnd (s : Cpu) : Cpu :=
  let flags := Flags.sub .q (used s) (s.regs.get .r12) s.flags
  {s with flags := flags
          rip := if (used s).toNat < (s.regs.get .r12).toNat then s.rip+7#64 else s.rip+77#64}

theorem end_run (live : s.ms = none) (can : canonical (s.rip+77#64) = true) :
    X86.run finished s = checkedEnd s := by
  simp only [finished,X86.run,List.foldl_cons,List.foldl_nil,cmpMR _ _ _ _ _ live]
  rw [branch _ _ _ (by exact live) (by simpa [BitVec.add_assoc] using can)]
  simp [checkedEnd,used,Cc.eval,Flags.sub,Flags.subCF,Value.uval,Value.trunc_q,BitVec.add_assoc]
  split <;> split <;> first | rfl | omega

theorem end_events (live : s.ms = none) :
    rangeEvents finished s = record s.rip finished (finishRows (s.regs.get .rsp)) := by
  simp only [finished,record,finishRows,rangeEvents,cmpMR _ _ _ _ _ live]
  simp [rd,localAccesses,dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

theorem Loaded.canonical (ready : Loaded c s) {k : Nat} (within : k < 612) :
    canonical (addr c.base k) = true :=
  (ready.worker.text.code k (by
    change _ < byteLength (chunks (.worker c.image))
    rw [worker_length];exact within)).1

theorem Written.finish (w : Written p s i) (loaded : Loaded c s) (pc : s.rip = addr c.base 515) :
    Path c s (record (addr c.base 515) finished (finishRows p.sp)) (checkedEnd s) ∧
      Written p (checkedEnd s) i ∧ (checkedEnd s).rip = p.nextPC i := by
  have can : canonical (s.rip + 77#64) = true := by
    rw [pc,addr,BitVec.add_assoc]
    exact loaded.canonical (k := 592) (by decide)
  have r : Granted c.auth (rd (p.sp+8#64)) := p.slotRead (i := 8) (by decide)
  have path := loaded.worker.recorded (checked_finished_515 c.image) pc
    (by rw [end_run w.live can]; exact w.live) (end_events w.live)
    (by simp [finishRows,w.stable.stack,r])
  rw [end_run w.live can,pc,w.stable.stack] at path
  have h := w.stable
  refine ⟨path,⟨⟨h.stack,h.len,h.work,h.output,path.df.trans h.direction⟩,w.tag,w.live,
    w.material,w.output,w.active,⟨w.counters.counter,w.counters.position⟩,w.digest⟩,?_⟩
  have size : used s = BitVec.ofNat 64 (written p.n (i+1)) := by
    rw [used,h.stack];exact w.counters.position
  have valid := p.length
  unfold maxLength at valid
  have bound : written p.n (i+1) ≤ p.n := Nat.min_le_left _ _
  simp only [checkedEnd,size,pc,h.len,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : p.n < 2^64),Nat.mod_eq_of_lt (by omega : written p.n (i+1) < 2^64),
    advance_iff,Plan.nextPC,addr,BitVec.add_assoc]
  rfl

theorem Hashed.publish (h : Hashed p s i) (loaded : Loaded c s) :
    ∃ t, Path c s (p.publishLog i) t ∧ Frame p s t ∧ Written p t i ∧ t.rip = p.nextPC i := by
  obtain ⟨first,f,ready⟩ := h.clip loaded
  obtain ⟨mid,copy,g,w,pc⟩ := ready.copy (loaded.keep first)
  have earlier := first.append copy
  obtain ⟨last,next,whereTo⟩ := w.finish (loaded.keep earlier) pc
  exact ⟨_,earlier.append last,f.trans (g.trans (Frame.unchanged rfl)),next,whereTo⟩

#print axioms end_run
#print axioms end_events
#print axioms Loaded.canonical
#print axioms Written.finish
#print axioms Hashed.publish

end Crypto.BlsXmd.X86_64
