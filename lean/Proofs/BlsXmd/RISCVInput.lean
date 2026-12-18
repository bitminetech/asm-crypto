import Proofs.BlsXmd.RISCVFirst
import Proofs.BlsXmd.RISCVLength

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
namespace Crypto.BlsXmd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Instruction Width Branch Memory)
open Crypto.Poly1305.RISCV64 (Op checkFragment fragment_replay Replay execute CodeGrants
  loaded DataGrants)
open Crypto.HMACSHA256.RISCV64 (enterCode returnCode enteredFrame restoredFrame)

open Crypto.Poly1305.RISCV64 (observations dataEvents data_grants_of_events)
open Crypto.RISCV64 (reg_zero reg_put reg_write memory_write pc_write reg_advance pc_advance)
open Crypto.BlsXmd.ARM64 (addr addr_add addr_ne addr_succ Writes Holds)
open Crypto.ARM64.Imported (canRead_write8 canWrite_write8 perm_write8 cells_write8_outside read8_write8)


open Crypto.RISCV64 (CallerEntry CallResult FrameResult ImageExecution PermittedPath callCode
  callSteps call_instruction_count callerInput callerOutput callerStack callerImage callBorrow
  BorrowAgreement MemorySchedule memoryEvent accessTrace SamePublicCall)
open Crypto.HMACSHA256.RISCV64 (ShaCode ShaResources establish_sha_entry shaInstructionEvents
  sha_instruction_events_public sha_events_flatten ScopedPermissions)
open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.Baseline (Region BorrowScope CallAccess)
open Crypto.RISCV64.SailPort
open EthLib.Cryptography.Hash.Sha256 renaming hash → sha

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restrictMem restricted_scope
  restricted_read64 restricted_read8 restricted_read restricted_write restricted_exec)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq read8_of_cell allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Kzg.Challenge.RISCV64 (restore_replay)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_inside
  regionSlice_valid regionSlices_disjoint)
open Crypto.BlsXmd.ARM64 (part_mem part_byte Same)

open Crypto.BlsXmd.ARM64 (addr_aligned)
open Crypto.RISCV64 (entryStack)



variable {c : Context} {p : Plan c} {s t u : CPU} {i j n : Nat} {dst : Bool}
  {site : HashSite} {events trace : Events} {a : ByteArray}

open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite
  writeWords_outside writeWords_byte read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (execute_append observations_append)

open Crypto.BlsXmd.ARM64 (transfer transfer_data read_slice)
variable {seed : Bool}


open Crypto.BlsXmd.ARM64 (zeroBlock withLength length_size triple_frame triple_data trunc_nat)
open Crypto.Reference (ByteList)
theorem Tagged.store (g : Tagged p s) (st : Stable p t)
    (w : Writes s.mem t.mem (addr p.work.base j) n) (low : 368 ≤ j) (fit : j+n ≤ p.work.bytes) :
    Tagged p t := by
  have small : p.work.base.toNat+p.work.bytes ≤ 2^64 := p.window.valid
  have sf := p.suffix_size
  exact ⟨st,g.output.store w fit,w.away g.suffix (by omega) (by omega) (by omega),
    (w.word_away (k := 336) (by omega) (by decide) (by omega)).trans g.count⟩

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
  hash : region.Disjoint (stackRegion p.sp 480)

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

theorem Input.words (x : Input p a) (h : Rights c.sc s.mem) :
    s.mem.canRead (x.region.base+8#64) 8 = true ∧
    s.mem.canRead (x.region.base+16#64) 8 = true := by
  have read := h.load x.valid (fun q hit => .inl (x.share q hit))
  have size := x.extent
  exact ⟨read 8 8 (by omega),read 16 8 (by omega)⟩

theorem Input.copy (x : Input p a) (h : Stable p s) (dst : Bool)
    (src : s.reg (source dst) = x.ptr) (dest : s.reg 6#5 = addr p.work.base j)
    (count : s.reg 28#5 = BitVec.ofNat 64 a.size) (room : j+a.size ≤ p.work.bytes) :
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
    (src : s.reg (source dst) = x.ptr)
    (path : Prefix dst s t a.size a.size) : Holds t.mem (s.reg 6#5) a := by
  apply path.copy
  rw [src]
  exact Holds.of_encoded data

structure Sealed (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 218
  register : s.reg 9#5 = msg.region.base
  message : msg.Encoded s

structure Padded (p : Plan c) (msg : Input p p.msg) (s : CPU) : Prop extends Tagged p s where
  pc : s.pc = addr c.base 234
  register : s.reg 9#5 = msg.region.base
  message : msg.Encoded s
  zeros : Holds s.mem p.data zeroBlock

variable {msg : Input p p.msg}

theorem pad_data (s : CPU) (base : Addr) :
    Holds (writeWords s.mem base (fun _ => 0#64) 8) base (ByteArray.mk (Array.replicate 64 0)) := by
  intro i
  have hi : i.val < 64 := i.isLt
  let k : Fin 8 := ⟨i.val % 8,by omega⟩
  have eq : 8*(i.val/8)+k.val = i.val := by dsimp [k];omega
  have z := writeWords_byte s.mem base (fun _ => 0#64)
    8 (i.val/8) k (by omega) (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,eq] at z
  change (writeWords s.mem base (fun _ => 0#64) 8).read8
    (addr base i.val) = ((Array.replicate 64 (0 : UInt8))[i.val]).toBitVec
  simp [addr,z]

theorem Sealed.pad (r : Sealed p msg s) (loaded : c.Ready s) :
    ∃ t, c.Local s (p.wordLog false 8) t ∧ Frame p s t ∧ Padded p msg t := by
  obtain ⟨t,run,f⟩ := r.stable.fill false r.pc loaded _ (Nat.le_refl _)
  have w : Writes s.mem t.mem (addr p.work.base 368) 64 := f.writes
  have cap := p.bound
  have fit : 368+64 ≤ p.work.bytes := by omega
  have data : Holds t.mem p.data zeroBlock := by
    rw [f.mem]
    exact pad_data s p.data
  exact ⟨t,run,f.frame,r.toTagged.store (f.stable r.stable) w (by decide) fit,f.pc,
    (f.other _ (by decide) (by decide) (by decide) (by decide)).trans r.register,
    r.message.store w fit,data⟩

#print axioms Tagged.store
#print axioms Plan.seed_eq
#print axioms Plan.packet_size
#print axioms Input.extent
#print axioms Input.Encoded.keep
#print axioms Input.Encoded.store
#print axioms Input.Encoded.hash
#print axioms Input.words
#print axioms Input.copy
#print axioms Input.Encoded.copied
#print axioms pad_data
#print axioms Sealed.pad

end Crypto.BlsXmd.RISCV64
