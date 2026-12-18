import Proofs.BlsXmd.ARMSeedTail
import Proofs.BlsXmd.ARMArguments

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 790000
namespace Crypto.BlsXmd.ARM64

open Arm64 (Reg Instr Memory)
open Crypto.ARM64.Imported

open Arm64 hiding State
local notation "CPU" => Arm64.State
open Crypto.HMACSHA256.ARM64 (programAt decodedEvents writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_byte read64_eq_of_cells)

open Crypto.Baseline
open Crypto.BlsFp12Mul.ARM64 (view view_reg view_sp view_live view_pc view_mem view_scoped code_view)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (Replay localInstruction checkStraightLine_permitted)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion)
open Crypto.Kzg.Challenge.ARM64 (linked_readable)
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.ARM64.SHA (PreservedVectors)
open EthLib.Cryptography.Bls.HashToCurve (i2osp)

variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat}
  {site : HashSite} {events : List InstructionObservation} {a : ByteArray}

open Crypto.Reference (ByteList)
open Crypto.HMACSHA256 (EncodedByteList)

structure Input (p : Plan c) (a : ByteArray) where
  region : Region
  offset : Nat
  size : Nat
  layout : ByteList.WellFormed ⟨size,offset,a⟩
  accessible : size ≤ region.bytes
  valid : region.Valid
  share : ∀ q, region.Contains q → c.sc.shared q
  work : region.Disjoint p.work
  uniform : region.Disjoint p.uniform
  saved : region.Disjoint p.save
  hash : region.Disjoint (stackRegion p.sp 416)

def Input.list (x : Input p a) : ByteList := ⟨x.size,x.offset,a⟩
def Input.Encoded (x : Input p a) (s : CPU) := EncodedByteList s.mem x.region.base x.list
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

theorem Input.Encoded.keep (data : x.Encoded s) (same : Same s.mem t.mem x.region) :
    x.Encoded t := EncodedByteList.preserved data x.layout x.accessible x.valid same

theorem Input.Encoded.store (data : x.Encoded s)
    (w : Writes s.mem t.mem (addr p.work.base i) n) (fit : i+n ≤ p.work.bytes) :
    x.Encoded t := data.keep (w.apart p.window.valid fit x.work)

theorem Input.Encoded.hash (data : x.Encoded (c.cpu s)) {b : ByteArray}
    (g : Stable p (c.cpu s)) (call : c.Call s t site b events) : x.Encoded (c.cpu t) :=
  data.keep (call_away g call x.region x.hash x.work)

theorem Input.words (x : Input p a) (h : Access c.sc s.mem) :
    s.mem.canRead (x.region.base+8#64) 8 = true ∧
    s.mem.canRead (x.region.base+16#64) 8 = true := by
  have read := h.load x.valid (fun q hit => .inl (x.share q hit))
  have size := x.extent
  exact ⟨read 8 8 (by omega),read 16 8 (by omega)⟩

theorem Input.copy (x : Input p a) (h : Stable p s) (dst : Bool)
    (src : s.readReg64 (source dst) = x.ptr) (dest : s.readReg64 .x10 = addr p.work.base j)
    (count : s.readReg64 .x12 = BitVec.ofNat 64 a.size) (room : j+a.size ≤ p.work.bytes) :
    CopyArgs dst s a.size := by
  have size := x.extent
  have bound : x.region.base.toNat+x.region.bytes ≤ 2^64 := x.valid
  have lo : 24 ≤ x.offset := x.layout.1
  have fromX := regionSlice_inside x.region x.offset a.size x.valid size.2
  have toW := regionSlice_inside p.work j a.size p.window.valid room
  exact Protected.copy h.rights x.valid p.window.valid (fun q hit => .inl (x.share q hit))
    p.window.workHeld src dest count size.2 room (by omega)
    (fun q hit => x.work q ⟨fromX q hit.1,toW q hit.2⟩)

theorem Input.Encoded.copied (data : x.Encoded s) {dst : Bool}
    (src : s.readReg64 (source dst) = x.ptr)
    (path : Prefix dst s t a.size a.size) : Holds t.mem (s.readReg64 .x10) a := by
  apply path.copy
  rw [src]
  exact Holds.of_encoded data

structure Sealed (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 208
  register : s.readReg64 .x19 = msg.region.base
  message : msg.Encoded s

structure Padded (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 228
  register : s.readReg64 .x19 = msg.region.base
  message : msg.Encoded s
  zeros : Holds s.mem p.data zeroBlock

variable {msg : Input p p.msg}

theorem Sealed.pad (r : Sealed p msg s) (loaded : (c.code .worker).CodeLoaded s.mem) :
    c.Local s (padEvents s) (padState s) ∧ Frame p s (padState s) ∧ Padded p msg (padState s) := by
  have h := r.stable
  have cap := p.bound
  have write := h.rights.store p.window.valid p.window.workHeld
  have w0 : s.mem.canWrite (s.readReg64 .x26) 8 = true := by
    rw [h.data];exact write 368 8 (by omega)
  have w1 : s.mem.canWrite (s.readReg64 .x26+8#64) 8 = true := by
    rw [h.data,Plan.data,addr,BitVec.add_assoc];exact write 376 8 (by omega)
  have w2 : s.mem.canWrite (s.readReg64 .x26+16#64) 8 = true := by
    rw [h.data,Plan.data,addr,BitVec.add_assoc];exact write 384 8 (by omega)
  have w3 : s.mem.canWrite (s.readReg64 .x26+24#64) 8 = true := by
    rw [h.data,Plan.data,addr,BitVec.add_assoc];exact write 392 8 (by omega)
  have w4 : s.mem.canWrite (s.readReg64 .x26+32#64) 8 = true := by
    rw [h.data,Plan.data,addr,BitVec.add_assoc];exact write 400 8 (by omega)
  have w5 : s.mem.canWrite (s.readReg64 .x26+40#64) 8 = true := by
    rw [h.data,Plan.data,addr,BitVec.add_assoc];exact write 408 8 (by omega)
  have w6 : s.mem.canWrite (s.readReg64 .x26+48#64) 8 = true := by
    rw [h.data,Plan.data,addr,BitVec.add_assoc];exact write 416 8 (by omega)
  have w7 : s.mem.canWrite (s.readReg64 .x26+56#64) 8 = true := by
    rw [h.data,Plan.data,addr,BitVec.add_assoc];exact write 424 8 (by omega)

  have live : (padState s).status = .Running := h.live
  have path := c.fragment (seed_exact c.image).1 r.pc loaded live
    (pad_step s w0 w1 w2 w3 w4 w5 w6 w7) (pad_events s w0 w1 w2 w3 w4 w5 w6 w7)
  have w : Writes s.mem (padState s).mem (addr p.work.base 368) 64 := by
    have d : addr p.work.base 368 = s.readReg64 .x26 := h.data.symm
    rw [d]
    exact Writes.words s.mem _ (fun _ => 0#64) 8
  have fit : 368+64 ≤ p.work.bytes := by omega
  have st : Stable p (padState s) :=
    ⟨h.stack,live,h.len,h.work,h.output,h.data,h.rights.keep w⟩
  have plain : Plain s (padState s) := ⟨rfl,rfl,rfl,rfl⟩
  have data := pad_data s
  rw [h.data] at data
  refine ⟨path,plain.work w fit,r.toTagged.store st w (by decide) fit,?_,r.register,
    r.message.store w fit,data⟩
  change s.pc+20 = _
  rw [r.pc,addr,BitVec.add_assoc];rfl

#print axioms Input.extent
#print axioms Input.Encoded.keep
#print axioms Input.Encoded.store
#print axioms Input.Encoded.hash
#print axioms Input.words
#print axioms Input.copy
#print axioms Input.Encoded.copied
#print axioms Sealed.pad

end Crypto.BlsXmd.ARM64
