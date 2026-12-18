import Proofs.BlsXmd.X86Plan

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

def Plan.slots (p : Plan c) : Region := ⟨p.sp,24⟩

theorem Plan.slotsValid (p : Plan c) : p.slots.Valid := by
  have h : p.sp.toNat+80 ≤ 2^64 := p.saves
  change p.sp.toNat+24 ≤ 2^64
  omega

def Plan.spills (p : Plan c) := regionSlice p.save 24 56

def Outside (p : Plan c) (s t : Cpu) : Prop :=
  ∀ r : Region, r.Disjoint p.save → r.Disjoint (stackRegion p.sp 512) →
    r.Disjoint p.work → r.Disjoint p.uniform → Same (byteView s.mem) (byteView t.mem) r

structure Frame (p : Plan c) (s t : Cpu) : Prop where
  saved : Same (byteView s.mem) (byteView t.mem) p.spills
  away : Outside p s t

theorem Frame.trans (x : Frame p s t) (y : Frame p t u) : Frame p s u :=
  ⟨x.saved.trans y.saved,fun r a b d e => (x.away r a b d e).trans (y.away r a b d e)⟩

theorem Frame.unchanged (h : t.mem = s.mem) : Frame p s t := by
  exact ⟨by rw [h];exact Same.refl _ _,fun _ _ _ _ _ => by rw [h];exact Same.refl _ _⟩

theorem Frame.slots (w : Writes (byteView s.mem) (byteView t.mem) (addr p.sp i) n)
    (fits : i+n ≤ 24) : Frame p s t := by
  have sep := regionSlices_disjoint p.save i n 24 56 p.saves fits (by change 24+56 ≤ 80;decide)
  exact ⟨w.within (w := p.save) p.saves (by change _ ≤ 80;omega) fun q h => sep q h.symm,
    fun _ apart _ _ _ => w.apart (w := p.save) p.saves (by change _ ≤ 80;omega) apart⟩

theorem Plan.spillInside (p : Plan c) (q : Val) (h : p.spills.Contains q) : p.save.Contains q :=
  regionSlice_inside _ _ _ p.saves (by change 24+56 ≤ 80;decide) _ h

theorem Frame.of_save (h : Same (byteView s.mem) (byteView t.mem) p.save) (away : Outside p s t) :
    Frame p s t := ⟨h.sub p.spillInside,away⟩

theorem Frame.work (w : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base i) n)
    (fits : i+n ≤ p.work.bytes) : Frame p s t :=
  .of_save (w.apart p.window.valid fits p.saveWork)
    (fun _ _ _ apart _ => w.apart p.window.valid fits apart)

theorem Frame.output (w : Writes (byteView s.mem) (byteView t.mem) (addr p.uniform.base i) n)
    (fits : i+n ≤ p.uniform.bytes) : Frame p s t :=
  .of_save (w.apart p.valid fits p.saveOutput)
    (fun _ _ _ _ apart => w.apart p.valid fits apart)

theorem Frame.hash (h : Called c p.sp p.work s t site a ev) : Frame p s t :=
  .of_save (h.apart p.saveStack p.saveWork) (fun _ _ stack work _ => h.apart stack work)

def slotWord (s : Cpu) (sp : Val) (i : Nat) := s.mem.readSize .q (addr sp i)

theorem slot_same (h : Same (byteView s.mem) (byteView t.mem) p.save) (fit : i+8 ≤ 80) :
    slotWord t p.sp i = slotWord s p.sp i := by
  rw [slotWord,slotWord,byteView_read64,byteView_read64]
  exact h.word p.saves i fit

structure Counters (p : Plan c) (s : Cpu) (i done : Nat) : Prop where
  counter : slotWord s p.sp 0 = BitVec.ofNat 64 (i+1)
  position : slotWord s p.sp 8 = BitVec.ofNat 64 (written p.n done)

theorem Counters.same (x : Counters p s i k) (h : Same (byteView s.mem) (byteView t.mem) p.save) :
    Counters p t i k :=
  ⟨(slot_same h (by decide)).trans x.counter,(slot_same h (by decide)).trans x.position⟩

theorem Counters.store (x : Counters p s i k)
    (w : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base off) n)
    (fits : off+n ≤ p.work.bytes) : Counters p t i k :=
  x.same (w.apart p.window.valid fits p.saveWork)

structure Progress (p : Plan c) (s : Cpu) (i : Nat) : Prop where
  stable : Stable p s
  tag : Tagged p s
  live : s.ms = none
  material : Material p (byteView s.mem)
  output : Published p (byteView s.mem) i
  active : i < rounds p.n
  counters : Counters p s i i

structure RoundStart (p : Plan c) (s : Cpu) (i : Nat) : Prop extends Progress p s i where
  pc : s.rip = addr c.base 402
  previous : Holds (byteView s.mem) p.data (Crypto.BlsXmd.previous p.seed p.suffix i)

structure Hashed (p : Plan c) (s : Cpu) (i : Nat) : Prop extends Progress p s i where
  pc : s.rip = addr c.base 476
  digest : Holds (byteView s.mem) (addr p.work.base 40) (sha (p.pre i))

def HashLog (p : Plan c) (site : HashSite) (len : Nat) (log : List Event) : Prop :=
  ∃ s t a, Called c p.sp p.work s t site a log ∧ a.size = len

def Plan.cost (_p : Plan c) (len : Nat) := 7+hashSteps c.image len

theorem HashLog.bound (h : HashLog p site n ev) : ev.length ≤ p.cost n := by
  obtain ⟨_,_,a,run,rfl⟩ := h
  exact Nat.le_of_eq run.steps

theorem HashLog.public (l : HashLog p site n ev) (r : HashLog q site n trace)
    (image : c.image = d.image) (base : c.base = d.base) (stack : p.sp = q.sp)
    (work : p.work = q.work) : ev = trace := by
  obtain ⟨_,_,_,left,a⟩ := l
  obtain ⟨_,_,_,right,b⟩ := r
  exact left.public right image base stack (congrArg Region.base work) (a.trans b.symm)

theorem Plan.slotRead (p : Plan c) (fit : i+8 ≤ 24) : Granted c.auth (rd (addr p.sp i)) := by
  apply Context.read (r := p.slots) _ p.slotsValid fit
  intro q h
  exact .inr (p.slotHeld q h)

theorem Plan.slotWrite (p : Plan c) (fit : i+8 ≤ 24) : Granted c.auth (wr (addr p.sp i)) :=
  Context.write p.slotHeld p.slotsValid fit

#print axioms Plan.slotsValid
#print axioms Frame.trans
#print axioms Frame.unchanged
#print axioms Frame.slots
#print axioms Plan.spillInside
#print axioms Frame.of_save
#print axioms Frame.work
#print axioms Frame.output
#print axioms Frame.hash
#print axioms slot_same
#print axioms Counters.same
#print axioms Counters.store
#print axioms HashLog.bound
#print axioms HashLog.public
#print axioms Plan.slotRead
#print axioms Plan.slotWrite

end Crypto.BlsXmd.X86_64
