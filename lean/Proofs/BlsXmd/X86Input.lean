import Proofs.BlsXmd.X86FillPath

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

structure WithTag (p : Plan c) (s : Cpu) : Prop where
  stable : Stable p s
  tag : Tagged p s
  live : s.ms = none
  suffix : Holds (byteView s.mem) (addr p.work.base 72) p.suffix
  output : Published p (byteView s.mem) 0

theorem WithTag.store (h : WithTag p s) (g : Stable p t) (tag : Tagged p t) (live : t.ms = none)
    (w : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base i) n)
    (low : 368 ≤ i) (fit : i+n ≤ p.work.bytes) : WithTag p t := by
  have small : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  have sf := p.suffix_size
  exact ⟨g,tag,live,w.away h.suffix (by omega) (by omega) (by omega),h.output.store w fit⟩

def Plan.seedBytes (p : Plan c) := seedInput p.msg p.dst p.n

theorem Plan.seed_eq (p : Plan c) : p.seedBytes = withLength p.msg p.n ++ p.suffix :=
  seed_bytes _ _ _

theorem Plan.packet_size (p : Plan c) :
    p.seedBytes.size = 67+p.msg.size+p.suffix.size := Crypto.BlsXmd.seed_size _ _ _

structure Input (p : Plan c) (a : ByteArray) where
  region : Region
  offset : Nat
  size : Nat
  layout : ByteList.WellFormed ⟨size,offset,a⟩
  accessible : size ≤ region.bytes
  valid : region.Valid
  aligned : region.base.toNat % 8 = 0
  share : ∀ q, region.Contains q → c.sc.shared q
  work : region.Disjoint p.work
  uniform : region.Disjoint p.uniform
  saved : region.Disjoint p.save
  hash : region.Disjoint (stackRegion p.sp 512)

def Input.list (x : Input p a) : ByteList := ⟨x.size,x.offset,a⟩
def Input.Encoded (x : Input p a) (s : Cpu) := EncodedByteList (byteView s.mem) x.region.base x.list
def Input.ptr (x : Input p a) := addr x.region.base x.offset

variable {x : Input p a}

theorem Input.extent (x : Input p a) :
    24 ≤ x.region.bytes ∧ x.offset+a.size ≤ x.region.bytes := by
  obtain ⟨lo,_,hi,len⟩ := x.layout
  change 24 ≤ x.offset at lo
  change x.offset ≤ x.size at hi
  change a.size ≤ x.size-x.offset at len
  have room := x.accessible
  omega

theorem Input.Encoded.keep (data : x.Encoded s) (same : Same (byteView s.mem) (byteView t.mem) x.region) :
    x.Encoded t := EncodedByteList.preserved data x.layout x.accessible x.valid same

theorem Input.Encoded.store (data : x.Encoded s)
    (w : Writes (byteView s.mem) (byteView t.mem) (addr p.work.base i) n) (fit : i+n ≤ p.work.bytes) :
    x.Encoded t := data.keep (w.apart p.window.valid fit x.work)


theorem Input.Encoded.hash (data : x.Encoded s) (call : Called c p.sp p.work s t site b ev) :
    x.Encoded t := data.keep (call.apart x.hash x.work)

theorem Input.read (x : Input p a) (fit : i+8 ≤ x.region.bytes) :
    Granted c.auth (rd (addr x.region.base i)) :=
  Context.read (fun q h => .inl (x.share q h)) x.valid fit

def Input.log (x : Input p a) (off k : Nat) :=
  copyEvents (addr c.base off) x.ptr (addr p.work.base k) a.size

theorem Input.Encoded.copy (data : x.Encoded s) (ready : Loaded c s) (g : Stable p s)
    (live : s.ms = none) (parsed : CopyAt c.image off) (small : off < 2^64)
    (pc : s.rip = addr c.base off) (si : s.regs.get .rsi = x.ptr)
    (di : s.regs.get .rdi = addr p.work.base k) (cx : s.regs.get .rcx = BitVec.ofNat 64 a.size)
    (room : k+a.size ≤ p.work.bytes) :
    ∃ t, Path c s (x.log off k) t ∧ CopyResult a.size s t ∧
      Writes (byteView s.mem) (byteView t.mem) (addr p.work.base k) a.size ∧
      Holds (byteView t.mem) (addr p.work.base k) a := by
  have size := x.extent
  have bound : x.region.base.toNat+x.region.bytes ≤ 2^64 := x.valid
  have lo : 24 ≤ x.offset := x.layout.1
  have fromX := regionSlice_inside x.region x.offset a.size x.valid size.2
  have toW := regionSlice_inside p.work k a.size p.window.valid room
  obtain ⟨t,path,res,w⟩ := move_bytes ready parsed small pc live g.direction x.valid p.window.valid
    (fun q h => .inl (x.share q h)) p.window.workHeld si di cx size.2 room (by omega)
    (fun q h => x.work q ⟨fromX q h.1,toW q h.2⟩)
  refine ⟨_,path,res,w,?_⟩
  rw [← di];apply res.data
  rw [si];exact Holds.of_encoded data

structure Sealed (p : Plan c) (msg : Input p p.msg) (s : Cpu) : Prop extends WithTag p s where
  pc : s.rip = addr c.base 160
  register : s.regs.get .rbx = msg.region.base
  message : msg.Encoded s

structure Padded (p : Plan c) (msg : Input p p.msg) (s : Cpu) : Prop extends WithTag p s where
  pc : s.rip = addr c.base 225
  register : s.regs.get .rbx = msg.region.base
  message : msg.Encoded s
  dest : s.regs.get .rcx = addr p.work.base 432
  zeros : Holds (byteView s.mem) p.data zeroBlock

#print axioms WithTag.store
#print axioms Plan.seed_eq
#print axioms Plan.packet_size
#print axioms Input.extent
#print axioms Input.Encoded.keep
#print axioms Input.Encoded.store
#print axioms Input.Encoded.hash
#print axioms Input.read
#print axioms Input.Encoded.copy

end Crypto.BlsXmd.X86_64
