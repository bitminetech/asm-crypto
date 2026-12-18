import Proofs.BlsXmd.X86Index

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

def forSuffix (s : Cpu) : Cpu :=
  {s with regs := (s.regs.set .rsi (s.regs.get .r13 + 64#64)).set .rcx (s.regs.get .rbp)
          rip := s.rip + 7#64}

theorem suffix_run (live : s.ms = none) : X86.run suffixArgs s = forSuffix s ∧
    rangeEvents suffixArgs s = record s.rip suffixArgs [[],[]] := by
  simp (disch := exact live) only [suffixArgs,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,lea_q,move_q]
  simp (config := {decide := true}) [forSuffix,Regs.get_set_ne,BitVec.add_assoc,localAccesses,
    dataAccesses,operandAccess]

def withCount (s : Cpu) : Cpu :=
  let src := s.regs.get .r13 + 360#64
  let out := s.regs.get .rdi
  {s with regs := ((s.regs.set .rax src).set .rdx out).set .rdx (out-src)
          flags := Flags.sub .q out src s.flags
          rip := s.rip + 13#64}

theorem count_run (live : s.ms = none) : X86.run measured s = withCount s ∧
    rangeEvents measured s = record s.rip measured [[],[],[]] := by
  simp (disch := exact live) only [measured,X86.run,List.foldl_cons,List.foldl_nil,
    record,rangeEvents,lea_q,move_q,subRR]
  simp (config := {decide := true}) [withCount,Regs.get_set_ne,BitVec.add_assoc,localAccesses,
    dataAccesses,operandAccess]

theorem Stable.forSuffix (h : Stable p s) : Stable p (Crypto.BlsXmd.X86_64.forSuffix s) := by
  refine ⟨?_,?_,?_,?_,h.direction⟩
  all_goals simp (config := {decide := true}) [Crypto.BlsXmd.X86_64.forSuffix,
    Regs.get_set_ne,h.stack,h.len,h.work,h.output]

theorem Stable.counted (h : Stable p s) : Stable p (withCount s) := by
  refine ⟨?_,?_,?_,?_,h.direction⟩
  all_goals simp (config := {decide := true}) [withCount,Regs.get_set_ne,h.stack,h.len,h.work,h.output]

def suffixPC (seed : Bool) : Nat := if seed then 261 else 419
def suffixSite (seed : Bool) : HashSite := if seed then .seed else .block
def suffixLog (p : Plan c) (seed : Bool) (n : Nat) :=
  let pc := suffixPC seed
  record (addr c.base pc) suffixArgs [[],[]] ++
    copyEvents (addr c.base (pc+7)) (addr p.work.base 72) (addr p.work.base (368+n)) p.suffix.size ++
    record (addr c.base (pc+9)) measured [[],[],[]]

theorem suffix_checks (image : Image) (seed : Bool) :
    checkSequence (.worker image) (suffixPC seed) suffixArgs = true ∧
    CopyAt image (suffixPC seed+7) ∧ checkSequence (.worker image) (suffixPC seed+9) measured = true := by
  cases seed
  · exact ⟨checked_suffixArgs_419 image,checked_copyByte_426 image,checked_measured_428 image⟩
  · exact ⟨checked_suffixArgs_261 image,checked_copyByte_268 image,checked_measured_270 image⟩

theorem suffix_sizeLog (p : Plan c) (seed : Bool) (n : Nat) :
    (suffixLog p seed n).length = 2+(p.suffix.size+1)+3 := by
  simp only [suffixLog,List.length_append,copy_length,record_length]
  rfl

theorem count_packet (g : Stable p s) (live : s.ms = none)
    (fit : Fits p.work.bytes a) (payload : Holds (byteView s.mem) p.data a)
    (dest : s.regs.get .rdi = addr p.data a.size)
    (pc : s.rip = addr c.base (site.offset-43)) :
    Packet c p.sp p.work (withCount s) site a := by
  have h := g.counted
  refine ⟨fit,h.stack,h.work,?_,live,?_,payload⟩
  · change s.rip + 13#64 = _
    rw [pc,addr,BitVec.add_assoc]
    cases site <;> rfl
  · have src : s.regs.get .r13 + 360#64 = p.data := g.work ▸ p.buf_data
    simp only [withCount,Regs.get_set_same,src,dest,addr]
    rw [BitVec.add_comm,BitVec.add_sub_cancel]

#print axioms suffix_run
#print axioms count_run
#print axioms Stable.forSuffix
#print axioms Stable.counted
#print axioms suffix_checks
#print axioms suffix_sizeLog
#print axioms count_packet

end Crypto.BlsXmd.X86_64
