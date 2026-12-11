import Proofs.Ed25519PointEncode.RISCV64Code
import Models.Ed25519FreezeImage
import Proofs.Ed25519PointEncode.Reference
import Proofs.Ed25519FePow.RISCV64FreshContract
import Proofs.Poly1305.RISCV64MacStart
import Proofs.RISCV64.Generated.SailEd25519PointEncodeDecode

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText
  BorrowedPhase borrowedSegmentFromPermissions)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions FrameSlot frameSlots)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)

def encoderRegion (base : Addr) : Region := ⟨base, 158⟩
def powerBase (base : Addr) : Addr := base + BitVec.ofNat 64 powerOffset
def multiplyBase (base : Addr) : Addr := base + BitVec.ofNat 64 multiplyOffset
def freezeBase (base : Addr) : Addr := base + BitVec.ofNat 64 freezeOffset
def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 480#64, 480⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 128⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def exponentRegion (base : Addr) : Region := ⟨base + BitVec.ofNat 64 exponentOffset, 32⟩
def freezeRegion (base : Addr) : Region := ⟨freezeBase base, 186⟩

def readFootprint (base : Addr) (s : CPU) (p : Addr) : Prop :=
  (encoderRegion base).Contains p ∨ (Crypto.Ed25519.FePow.RISCV64.entryRegion (powerBase base)).Contains p ∨
    (Crypto.Ed25519.FePow.RISCV64.multiplierRegion (powerBase base)).Contains p ∨
    (freezeRegion base).Contains p ∨ (exponentRegion base).Contains p ∨ (inputRegion s).Contains p

def borrow (base : Addr) (s : CPU) : BorrowScope where
  shared := readFootprint base s
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

def pointAt (s : CPU) : PointBytes :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 ((inputRegion s).base + BitVec.ofNat 64 i.val))

structure Invocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  even : base.toNat % 2 = 0
  text : CallerText encodeInstructions base 158 cpu
  power : CallerText Crypto.Ed25519.FePow.RISCV64.instructions (powerBase base) 196 cpu
  multiply : CallerText Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base) 670 cpu
  freeze : CallerText Crypto.Ed25519.Freeze.riscvInstructions (freezeBase base) 186 cpu
  stack : ByteArea cpu (stackRegion cpu).base 480
  stackFits : 480 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  inputRAM : RAMWindow (inputRegion cpu).base 128
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputRAM : RAMWindow (outputRegion cpu).base 32
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  exponentRAM : RAMWindow (exponentRegion base).base 32
  exponentAligned : (exponentRegion base).base.toNat % 8 = 0
  exponentRead : ∀ p, (exponentRegion base).Contains p → cpu.mem.canRead p 1 = true
  returnEven : (cpu.reg 1#5).toNat % 2 = 0
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬readFootprint base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬readFootprint base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  permissions : ScopedPermissions (borrow base cpu) cpu.mem
  inputValid : WellFormed (pointAt cpu)
  literal : (memoryWords cpu (exponentRegion base).base).bytes = inverseExponent

def saved (s : CPU) := execute encodeEntryCode s

private theorem slotInBounds (slot : FrameSlot) (h : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun f => decide (f.index < 13)) = true by decide +kernel) slot h)

theorem localArea {base : Addr} (c : Invocation base) :
    ByteArea c.cpu (reservedStack c.cpu 96) 208 := by
  have stack := c.stack.slice 272 208 (by decide) (by decide) (by decide)
  have address : (stackRegion c.cpu).base + BitVec.ofNat 64 272 = reservedStack c.cpu 96 := by
    change c.cpu.reg 2#5 - 480#64 + 272#64 = c.cpu.reg 2#5 - 208#64
    bv_omega
  rw [← address]
  exact stack

private theorem byteAreaWriteWord {s : CPU} {base : Addr} {bytes : Nat}
    (area : ByteArea s base bytes) (off : Nat) (within : off + 8 ≤ bytes) (aligned : off % 8 = 0) :
    let a := Access.write (base + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let word := area.slice off 8 within aligned (by decide)
  have ok : (((base + BitVec.ofNat 64 off).toNat % 8 == 0) &&
      s.mem.canWrite (base + BitVec.ofNat 64 off) 8) = true := by
    rw [word.aligned, word.writable]
    rfl
  exact ⟨ok, word.ram⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem saved_placement {base : Addr} (c : Invocation base) :
    SegmentAccess encodeEntryImage encodeEntryCode c.cpu (saved c.cpu) := by
  have split : encodeEntryImage ++ encodeInstructions.drop 16 = encodeInstructions := List.take_append_drop _ _
  have grant (a : Access) (h : a ∈ dataEvents encodeEntryCode c.cpu) :
      a.permitted c.cpu.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    unfold encodeEntryCode at h
    rw [dataEvents_append] at h
    have empty (u : CPU) : dataEvents [scalar (.add 8 0 11) 2, scalar (.add 9 0 10) 2] u = [] := rfl
    rw [empty, List.append_nil, caller_enter_data] at h
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp h
    have fit := slotInBounds slot present
    exact byteAreaWriteWord (localArea c) (96 + 8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText base [] encodeEntryImage (encodeInstructions.drop 16) encodeEntryCode
    (by change c.cpu.pc = base + 0#64; simpa using c.entry) (c.entry.symm ▸ c.even) (by rw [List.nil_append, split]; exact c.text.loaded)
    158 c.text.ram c.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

theorem entryDecode (m : Machine) (n : Nat) (profile : DecodeProfile m) (bound : n < encodeEntryImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk encodeEntryImage m n := by
  have inWhole : n < instructions.length := Nat.lt_of_lt_of_le bound (by
    simp [encodeEntryImage, encodeInstructions, List.length_take])
  have member : n ∈ checkedEd25519PointEncodeStarts := by
    rw [← Option.some.inj ed25519pointencodeDecodeStartsComplete]
    exact List.mem_range.mpr inWhole
  have agrees := ed25519pointencodeDecodeAtStarts m profile n member
  have chunk : encodeEntryImage[n]! = instructions[n]! := by
    rw [getElem!_pos encodeEntryImage n bound, getElem!_pos instructions n inWhole]
    exact List.getElem_take
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

theorem saved_path {base : Addr} (c : Invocation base) :
    BorrowedPhase (borrow base c.cpu).protected c.cpu (saved c.cpu) :=
  borrowedSegmentFromPermissions (saved_placement c) (by decide +kernel) (by decide +kernel)
    entryDecode c.permissions

end Crypto.Ed25519.PointEncode.RISCV64
