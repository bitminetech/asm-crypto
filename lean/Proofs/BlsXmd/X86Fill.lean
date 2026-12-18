import Proofs.BlsXmd.X86Mix
import Proofs.BlsXmd.ARMTransfer
import Proofs.BlsXmd.ARMLength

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

def wordCode : Bool → List Instr
  | true => moveSeed.take 4
  | false => zeroPad.take 2

def wordState (s : Cpu) : Bool → Cpu
  | true =>
    let x := s.mem.readSize .q (s.regs.get .rcx)
    {s with regs := ((s.regs.set .rax x).set .rcx (s.regs.get .rcx + 8#64)).set .rdx (s.regs.get .rdx + 8#64)
            mem := s.mem.writeSize .q (s.regs.get .rdx) x
            rip := s.rip + 14#64}
  | false =>
    {s with regs := s.regs.set .rcx (s.regs.get .rcx + 8#64)
            mem := s.mem.writeSize .q (s.regs.get .rcx) (s.regs.get .rax)
            rip := s.rip + 7#64}

def wordRows (src dst : Val) : Bool → Rows
  | true => [[rd src],[wr dst],[],[]]
  | false => [[wr src],[]]

theorem word_run (live : s.ms = none) (seed : Bool) :
    X86.run (wordCode seed) s = wordState s seed ∧
    rangeEvents (wordCode seed) s =
      record s.rip (wordCode seed) (wordRows (s.regs.get .rcx) (s.regs.get .rdx) seed) := by
  cases seed <;>
    simp (disch := exact live) only [wordCode,moveSeed,zeroPad,List.take,X86.run,List.foldl_cons,
      List.foldl_nil,rangeEvents,record,wordRows,readQ,store_reg_q,lea_q] <;>
    simp (config := {decide := true}) [wordState,Regs.get_set_ne,BitVec.add_assoc,rd,wr,localAccesses,
      dataAccesses,operandAccess,Ea.addr,Ea.offset,Size.bytes]

def Plan.wordVal (p : Plan c) (s : Cpu) (seed : Bool) (i : Nat) : Val :=
  if seed then (byteView s.mem).read64 (addr p.buf (8* i)) else 0#64

def Plan.src (p : Plan c) (seed : Bool) := if seed then p.buf else p.data
def startPC (seed : Bool) : Nat := if seed then 329 else 169
def stride (seed : Bool) : Nat := if seed then 14 else 7

def Plan.wordEvents (p : Plan c) (seed : Bool) (i : Nat) :=
  record (addr c.base (startPC seed+stride seed* i)) (wordCode seed)
    (wordRows (addr (p.src seed) (8* i)) (addr p.data (8* i)) seed)

structure Filled (p : Plan c) (s t : Cpu) (seed : Bool) (i : Nat) : Prop where
  live : t.ms = none
  pc : t.rip = addr c.base (startPC seed+stride seed* i)
  src : t.regs.get .rcx = addr (p.src seed) (8* i)
  dst : seed = true → t.regs.get .rdx = addr p.data (8* i)
  zero : seed = false → t.regs.get .rax = 0#64
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → r ≠ .rdx → t.regs.get r = s.regs.get r
  mem : byteView t.mem = writeWords (byteView s.mem) p.data (p.wordVal s seed) i

variable {seed : Bool}

theorem Filled.word (f : Filled p s t seed i) (hi : i < 8) :
    byteView (wordState t seed).mem =
      writeWords (byteView s.mem) p.data (p.wordVal s seed) (i+1) := by
  have pos : addr p.buf 360 = p.data := p.buf_data
  cases seed
  · simp only [wordState,byteView_write64,f.src,f.zero rfl,f.mem,writeWords,
      Plan.src,Plan.wordVal,addr,Bool.false_eq_true,↓reduceIte]
  · have read : (byteView t.mem).read64 (addr p.buf (8* i)) =
        (byteView s.mem).read64 (addr p.buf (8* i)) := by
      rw [f.mem,← pos]
      exact (Writes.words _ _ _ i).word_away (by omega) (by omega) (by omega)
    simp only [wordState,byteView_write64,f.src,f.dst rfl,byteView_read64,f.mem,writeWords,
      Plan.src,Plan.wordVal,↓reduceIte]
    rw [show (writeWords _ _ _ _).read64 _ = _ from f.mem ▸ read]
    rfl

theorem Filled.next (f : Filled p s t seed i) (hi : i < 8) :
    Filled p s (wordState t seed) seed (i+1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,f.word hi⟩
  · cases seed <;> exact f.live
  · cases seed <;> simp [wordState,f.pc,addr,BitVec.add_assoc,Nat.mul_succ,← Nat.add_assoc,
      BitVec.ofNat_add,stride]
  · cases seed <;> simp (config := {decide := true}) [wordState,Regs.get_set_ne,f.src,addr,
      BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
  · rintro rfl
    simp [wordState,f.dst rfl,addr,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]
  · rintro rfl
    simp (config := {decide := true}) [wordState,Regs.get_set_ne,f.zero rfl]
  · intro r ha hc hd
    cases seed <;> simp only [wordState,Regs.get_set_ne _ _ _ _ hd.symm,
      Regs.get_set_ne _ _ _ _ hc.symm,Regs.get_set_ne _ _ _ _ ha.symm,f.regs r ha hc hd]

def fillCode (seed : Bool) : Nat → List Instr
  | 0 => []
  | n+1 => fillCode seed n ++ wordCode seed

def Plan.fillEvents (p : Plan c) (seed : Bool) : Nat → List Event
  | 0 => []
  | n+1 => p.fillEvents seed n ++ p.wordEvents seed n

theorem Filled.run (f : Filled p s s seed 0) (n : Nat) (hn : n ≤ 8) :
    Filled p s (X86.run (fillCode seed n) s) seed n ∧
    rangeEvents (fillCode seed n) s = p.fillEvents seed n := by
  induction n with
  | zero => exact ⟨f,rfl⟩
  | succ i ih =>
    obtain ⟨g,seen⟩ := ih (by omega)
    obtain ⟨stepEq,events⟩ := word_run g.live seed
    rw [fillCode,rangeEvents_append,runJoin,stepEq,seen,events,g.pc,g.src,Plan.fillEvents]
    refine ⟨g.next hn,?_⟩
    cases seed
    · rfl
    · rw [g.dst rfl];rfl

#print axioms word_run
#print axioms Filled.word
#print axioms Filled.next
#print axioms Filled.run

end Crypto.BlsXmd.X86_64
