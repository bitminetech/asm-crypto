import Proofs.Ed25519PointAdd.RISCV64Code
import Proofs.Ed25519PointEncode.RISCV64Entry
import Proofs.Ed25519PublicKey.RISCV64NativeFramePreservation
import Proofs.Ed25519PublicKey.RISCV64WideFrameEvents
import Proofs.SHA512Block.RISCV64GroupFrame
import Proofs.Ed25519Add.RISCV64Ambient
import Proofs.Ed25519Sub.RISCV64Ambient
import Proofs.Ed25519FePow.RISCV64FreshMul

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg InRegion)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess wordOffset wideEnter wideFrameOp wideEnter_effect run_linear_pc)
open Crypto.Ed25519.PublicKey.RISCV64 (wideFrameEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase
  borrowedSegmentFromPermissions forwardEven snapshotCode snapshotPair BorrowedSailTrace
  borrowedSegment_observed observePolyCode observePolyCode_length)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions FrameSlot frameSlots)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes caller_region_contains_offset)

def instructionRegion (base : Addr) : Region := ⟨base, 502⟩
def childBase (base : Addr) (operation : Operation) : Addr :=
  base + BitVec.ofNat 64 (fieldOffset operation)
def childInstructions : Operation → List (Array UInt8)
  | .multiply => Crypto.Ed25519.FeMul.RISCV64.instructions
  | .add => Crypto.Ed25519.Add.RISCV64.instructions
  | .sub => Crypto.Ed25519.Sub.RISCV64.instructions
def childRegion (base : Addr) : Operation → Region
  | .multiply => Crypto.Ed25519.FeMul.RISCV64.codeRegion (childBase base .multiply)
  | .add => Crypto.Ed25519.Add.RISCV64.Standard.codeRegion (childBase base .add)
  | .sub => Crypto.Ed25519.Sub.RISCV64.Standard.codeRegion (childBase base .sub)

def stackRegion (s : CPU) : Region := ⟨s.reg 2#5 - 752#64, 752⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 128⟩
def rightRegion (s : CPU) : Region := ⟨s.reg 11#5, 128⟩
def outputRegion (s : CPU) : Region := ⟨s.reg 12#5, 128⟩
def coefficientRegion (base : Addr) : Region := ⟨base + BitVec.ofNat 64 coefficientOffset, 32⟩

def shared (base : Addr) (s : CPU) (p : Addr) : Prop :=
  (instructionRegion base).Contains p ∨ (∃ op, (childRegion base op).Contains p) ∨
    ((inputRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (coefficientRegion base).Contains p)

def borrow (base : Addr) (s : CPU) : BorrowScope where
  shared := shared base s
  exclusive p := (stackRegion s).Contains p ∨ (outputRegion s).Contains p

def pointAt (s : CPU) (p : Addr) : PointBytes :=
  Vector.ofFn fun i => UInt8.ofBitVec (s.mem.read8 (p + BitVec.ofNat 64 i.val))

structure Invocation (base : Addr) where
  cpu : CPU
  entry : cpu.pc = base
  aligned : base.toNat % 8 = 0
  text : CallerText instructions base 502 cpu
  child : ∀ op, CallerText (childInstructions op) (childBase base op) (childRegion base op).bytes cpu
  stack : ByteArea cpu (stackRegion cpu).base 752
  stackFits : 752 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  inputRAM : RAMWindow (inputRegion cpu).base 128
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  inputRead : ∀ p, (inputRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  rightRAM : RAMWindow (rightRegion cpu).base 128
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  rightRead : ∀ p, (rightRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  coefficientRAM : RAMWindow (coefficientRegion base).base 32
  coefficientRead : ∀ p, (coefficientRegion base).Contains p → cpu.mem.canRead p 1 = true
  coefficientLoaded : ∀ i : Fin 32,
    UInt8.ofBitVec (cpu.mem.read8 ((coefficientRegion base).base + BitVec.ofNat 64 i.val)) =
      coefficientBytes[i.val]!
  outputRAM : RAMWindow (outputRegion cpu).base 128
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  outputWrite : ∀ p, (outputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  returnEven : (cpu.reg 1#5).toNat % 2 = 0
  stackShared : ∀ p, (stackRegion cpu).Contains p → ¬shared base cpu p
  outputShared : ∀ p, (outputRegion cpu).Contains p → ¬shared base cpu p
  stackOutput : (stackRegion cpu).Disjoint (outputRegion cpu)
  permissions : ScopedPermissions (borrow base cpu) cpu.mem
  inputValid : WellFormed (pointAt cpu (inputRegion cpu).base)
  rightValid : WellFormed (pointAt cpu (rightRegion cpu).base)

def saveCode : List Op := wideEnter 576 ++ [scalar (.add 8 0 12) 2]
def saveImage := instructions.take 15
def copyImage := (instructions.drop 15).take 64
def copyCode := snapshotCode 10#5 0 16 ++ snapshotCode 11#5 128 16
def saved (s : CPU) := execute saveCode s
def capturedCPU (s : CPU) := execute copyCode (saved s)

private theorem saveSplit : saveImage ++ instructions.drop 15 = instructions := by decide +kernel

private theorem slotInBounds (slot : FrameSlot) (h : slot ∈ frameSlots) : slot.index < 13 :=
  of_decide_eq_true (List.all_eq_true.mp
    (show frameSlots.all (fun f => decide (f.index < 13)) = true by decide +kernel) slot h)

private theorem readWord {s : CPU} {base : Addr} {n : Nat} (area : ByteArea s base n)
    (off : Nat) (within : off + 8 ≤ n) (aligned : off % 8 = 0) :
    let a := Access.read (base + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let word := area.slice off 8 within aligned (by decide)
  have ok : (((base + BitVec.ofNat 64 off).toNat % 8 == 0) &&
      s.mem.canRead (base + BitVec.ofNat 64 off) 8) = true := by
    rw [word.aligned, word.readable]
    rfl
  exact ⟨ok, word.ram⟩

private theorem writeWord {s : CPU} {base : Addr} {n : Nat} (area : ByteArea s base n)
    (off : Nat) (within : off + 8 ≤ n) (aligned : off % 8 = 0) :
    let a := Access.write (base + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let word := area.slice off 8 within aligned (by decide)
  have ok : (((base + BitVec.ofNat 64 off).toNat % 8 == 0) &&
      s.mem.canWrite (base + BitVec.ofNat 64 off) 8) = true := by
    rw [word.aligned, word.writable]
    rfl
  exact ⟨ok, word.ram⟩

theorem localArea {base : Addr} (c : Invocation base) :
    ByteArea c.cpu (reservedStack c.cpu 576) 688 := by
  have stack := c.stack.slice 64 688 (by decide) (by decide) (by decide)
  have address : (stackRegion c.cpu).base + BitVec.ofNat 64 64 = reservedStack c.cpu 576 := by
    change c.cpu.reg 2#5 - 752#64 + 64#64 = c.cpu.reg 2#5 - 688#64
    bv_omega
  rw [← address]
  exact stack

set_option maxRecDepth 8192 in
theorem save_placement {base : Addr} (c : Invocation base) :
    SegmentAccess saveImage saveCode c.cpu (saved c.cpu) := by
  have grant (a : Access) (h : a ∈ dataEvents saveCode c.cpu) :
      a.permitted c.cpu.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    unfold saveCode at h
    rw [dataEvents_append] at h
    have empty (u : CPU) : dataEvents [scalar (.add 8 0 12) 2] u = [] := rfl
    rw [empty, List.append_nil] at h
    unfold wideEnter at h
    rw [wideFrameEvents (s := c.cpu) (t := c.cpu) ⟨rfl, rfl⟩ _ (by decide +kernel),
      caller_enter_data] at h
    obtain ⟨slot, present, rfl⟩ := List.mem_map.mp h
    have fit := slotInBounds slot present
    exact writeWord (localArea c) (576 + 8 * slot.index) (by omega) (by omega)
  exact segmentFromLoadedText base [] saveImage (instructions.drop 15) saveCode
    (by change c.cpu.pc = base + 0#64; simpa using c.entry)
    (by rw [c.entry]; have := c.aligned; omega)
    (by rw [List.nil_append, saveSplit]; exact c.text.loaded)
    502 c.text.ram c.text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (grant a h).1) (fun a h => (grant a h).2)

theorem wholeDecode (m : Machine) (profile : DecodeProfile m) (n : Nat)
    (bound : n < instructions.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk instructions m n := by
  apply ed25519pointaddDecodeAtStarts m profile
  rw [← Option.some.inj ed25519pointaddDecodeStartsComplete]
  exact List.mem_range.mpr bound

theorem saveDecode (m : Machine) (n : Nat) (profile : DecodeProfile m) (bound : n < saveImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk saveImage m n := by
  have inWhole : n < instructions.length := Nat.lt_of_lt_of_le bound (by simp [saveImage])
  have agrees := wholeDecode m profile n inWhole
  have chunk : saveImage[n]! = instructions[n]! := by
    rw [getElem!_pos saveImage n bound, getElem!_pos instructions n inWhole]
    exact List.getElem_take
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

theorem saved_path {base : Addr} (c : Invocation base) :
    BorrowedPhase (borrow base c.cpu).protected c.cpu (saved c.cpu) :=
  borrowedSegmentFromPermissions (save_placement c) (by decide +kernel) (by decide +kernel)
    saveDecode c.permissions

private theorem pointSnapshot_keepsReg (s : CPU) (src : Reg) (off : Nat) (r : Reg) (preserve : r ≠ 5#5) (n : Nat) :
    (execute (snapshotCode src off n) s).reg r = s.reg r := by
  apply Crypto.Ed25519.FePow.RISCV64.execute_keeps_register
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [snapshotCode, List.all_append, ih, Bool.true_and]
    have a : (Crypto.SHA512Block.RISCV64.scalar (.load .double 5 src (BitVec.ofNat 64 (8*n))) 4).target = some 5#5 := rfl
    have b : (Crypto.SHA512Block.RISCV64.scalar (.store .double 5 2 (BitVec.ofNat 64 (off+8*n))) 2).target = none := rfl
    simp [snapshotPair]
    constructor
    · intro eq
      exact preserve (Option.some.inj (eq.symm.trans a))
    · intro eq
      have absurd : (some r : Option Reg) = none := eq.symm.trans b
      cases absurd

private theorem pointSnapshot_data (s : CPU) (src : Reg) (srcReg : src ≠ 5#5) (off n : Nat) (a : Access)
    (present : a ∈ dataEvents (snapshotCode src off n) s) :
    ∃ i < n, a = .read (s.reg src + wordOffset i) .double ∨
      a = .write (s.reg 2#5 + BitVec.ofNat 64 (off + 8 * i)) .double := by
  induction n with
  | zero => cases present
  | succ n ih =>
    simp only [snapshotCode, dataEvents_append, List.mem_append] at present
    rcases present with early | late
    · obtain ⟨i, fit, eq⟩ := ih early
      exact ⟨i, by omega, eq⟩
    · let mid := execute (snapshotCode src off n) s
      have data (u : CPU) : dataEvents (snapshotPair src off n) u =
          [.read (u.reg src + wordOffset n) .double,
            .write (u.reg 2#5 + BitVec.ofNat 64 (off + 8 * n)) .double] := by
        simp (config := {decide := true}) [snapshotPair, dataEvents,
          Crypto.SHA512Block.RISCV64.scalar, Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
          Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, wordOffset]
      rw [data] at late
      simp only [List.mem_cons, List.not_mem_nil, or_false] at late
      rw [pointSnapshot_keepsReg s src off src srcReg, pointSnapshot_keepsReg s src off 2#5 (by decide)] at late
      exact ⟨n, by omega, late⟩



set_option maxHeartbeats 1200000 in
theorem saved_regs (s : CPU) :
    (saved s).reg 2#5 = reservedStack s 576 ∧ (saved s).reg 10#5 = s.reg 10#5 ∧
    (saved s).reg 11#5 = s.reg 11#5 ∧ (saved s).reg 8#5 = s.reg 12#5 ∧ (saved s).pc = s.pc + 58#64 := by
  unfold saved saveCode
  rw [execute_append]
  let t := execute (wideEnter 576) s
  have e := wideEnter_effect s 576
  have raw (r : Reg) : t.reg r = (s.put 2#5 (reservedStack s 576)).reg r := by
    unfold CPU.reg
    rw [e.1]
  have sp : t.reg 2#5 = reservedStack s 576 := by rw [raw, Crypto.RISCV64.reg_put]; rfl
  have a0 : t.reg 10#5 = s.reg 10#5 := by rw [raw, Crypto.RISCV64.reg_put]; rfl
  have a1 : t.reg 11#5 = s.reg 11#5 := by rw [raw, Crypto.RISCV64.reg_put]; rfl
  have a2 : t.reg 12#5 = s.reg 12#5 := by rw [raw, Crypto.RISCV64.reg_put]; rfl
  have move : execute [scalar (.add 8 0 12) 2] t = (t.advance 2).put 8#5 (t.reg 12#5) := by
    simp [execute, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step]
    rw [show t.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero t, BitVec.zero_add]
  rw [move]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Crypto.RISCV64.reg_put, if_neg (by decide : (2#5 : Reg) ≠ 8#5), Crypto.RISCV64.reg_advance, sp]
    rfl
  · rw [Crypto.RISCV64.reg_put, if_neg (by decide : (10#5 : Reg) ≠ 8#5), Crypto.RISCV64.reg_advance, a0]
    rfl
  · rw [Crypto.RISCV64.reg_put, if_neg (by decide : (11#5 : Reg) ≠ 8#5), Crypto.RISCV64.reg_advance, a1]
    rfl
  · rw [Crypto.RISCV64.reg_put, if_pos rfl, a2]
    rfl
  · change t.pc + 2#64 = s.pc + 58#64
    have pc : t.pc = s.pc + 56#64 := by
      unfold t
      rw [run_linear_pc _ _ (by decide +kernel)]
      rfl
    rw [pc]
    bv_omega

private theorem copySplit : instructions.take 15 ++ copyImage ++ instructions.drop 79 = instructions :=
  by decide +kernel

theorem copyDecode (m : Machine) (n : Nat) (profile : DecodeProfile m) (bound : n < copyImage.length) :
    ChunkImageDecodeAt polyInstruction decodeChunk copyImage m n := by
  have small : n < 64 := by
    exact Nat.lt_of_lt_of_le bound (by decide +kernel)
  have inWhole : 15 + n < instructions.length := by
    have : instructions.length = 167 := by decide +kernel
    omega
  have agrees := wholeDecode m profile (15 + n) inWhole
  have chunk : copyImage[n]! = instructions[15+n]! := by
    rw [getElem!_pos copyImage n bound, getElem!_pos instructions _ inWhole]
    exact (List.getElem_take).trans List.getElem_drop
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem captured_counted {base : Addr} (c : Invocation base) :
    ∃ events, BorrowedSailTrace (borrow base c.cpu).protected c.cpu events (capturedCPU c.cpu) ∧
      events.length = 79 ∧
      events = observePolyCode saveCode c.cpu ++ observePolyCode copyCode (saved c.cpu) := by
  let s := saved c.cpu
  have prologue := saved_path c
  have perm (p : Addr) : s.mem.perm p = c.cpu.mem.perm p := prologue.permissions p
  have ran := borrowedSegment_observed (save_placement c) (by decide +kernel) (by decide +kernel)
    saveDecode c.permissions
  have text : CallerText instructions base 502 s := c.text.native ran
  have regs := saved_regs c.cpu
  have pc : s.pc = base + BitVec.ofNat 64 (byteLength (instructions.take 15)) := by
    rw [show s.pc = c.cpu.pc + 58#64 from regs.2.2.2.2, c.entry]
    rfl
  have even : s.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven _ _ (by have := c.aligned; omega) (by decide)
  have write : ByteArea s (s.reg 2#5) 256 := by
    rw [show s.reg 2#5 = reservedStack c.cpu 576 from regs.1]
    have src := (localArea c).slice 0 256 (by decide) (by decide) (by decide)
    change ByteArea c.cpu (reservedStack c.cpu 576 + 0#64) 256 at src
    rw [BitVec.add_zero] at src
    refine ⟨src.ram, src.aligned, ?_, ?_⟩
    · intro j hj
      exact ran.keepsRead _ _ (src.read j hj)
    · intro j hj
      rw [Arm64.Memory.canWrite, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm perm]
      exact src.write j hj
  have grantFor (u : CPU) (reg : Reg) (safe : reg ≠ 5#5) (off : Nat)
      (align : off % 8 = 0) (within : off + 128 ≤ 256) (rsp : u.reg 2#5 = s.reg 2#5)
      (region : Region) (area : region.bytes = 128) (ram : RAMWindow region.base 128)
      (origin : u.reg reg = region.base) (aligned : region.base.toNat % 8 = 0)
      (read : ∀ p, region.Contains p → c.cpu.mem.canRead p 1 = true)
      (a : Access) (present : a ∈ dataEvents (snapshotCode reg off 16) u) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    obtain ⟨i, fit, load | store⟩ := pointSnapshot_data u reg safe off 16 a present
    · rw [load, origin]
      have span : InRegion region.base 128 (region.base + wordOffset i) .double :=
        ⟨8 * i, by change 8 * i + 8 ≤ 128; omega, by change 8 * i % 8 = 0; omega, rfl⟩
      have bytes j (h : j < 128) : s.mem.canRead (region.base + BitVec.ofNat 64 j) 1 = true := by
        have valid : region.Valid := by unfold Region.Valid; rw [area]; exact ram.noWrap
        exact ran.keepsRead _ _ (read _ (caller_region_contains_offset _ valid j (by rwa [area])))
      exact ⟨span.permitted_read aligned (caller_read_of_bytes _ _ _ bytes),
        ram.offset (k := 8 * i) (size := 8) (by omega) (by decide)⟩
    · rw [store, rsp]
      exact writeWord write (off + 8 * i) (by omega) (by omega)
  have grant (a : Access) (present : a ∈ dataEvents copyCode s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    simp only [copyCode, dataEvents_append, List.mem_append] at present
    rcases present with first | last
    · exact grantFor s 10#5 (by decide) 0 (by decide) (by decide) rfl _ rfl
        c.inputRAM regs.2.1 c.inputAligned c.inputRead a first
    · let u := execute (snapshotCode 10#5 0 16) s
      have sp : u.reg 2#5 = s.reg 2#5 := pointSnapshot_keepsReg s 10#5 0 2#5 (by decide) 16
      have origin : u.reg 11#5 = (rightRegion c.cpu).base :=
        (pointSnapshot_keepsReg s 10#5 0 11#5 (by decide) 16).trans regs.2.2.1
      exact grantFor u 11#5 (by decide) 128 (by decide) (by decide) sp _ rfl
        c.rightRAM origin c.rightAligned c.rightRead a last
  have placed : SegmentAccess copyImage copyCode s (capturedCPU c.cpu) :=
    segmentFromLoadedText base (instructions.take 15) copyImage (instructions.drop 79)
      copyCode pc even (by rw [copySplit]; exact text.loaded)
      502 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (fun a h => (grant a h).1) (fun a h => (grant a h).2)
  have copied := borrowedSegment_observed placed (by decide +kernel) (by decide +kernel)
    copyDecode (c.permissions.preserved prologue.permissions)
  refine ⟨_, ran.append copied, ?_, rfl⟩
  rw [List.length_append, observePolyCode_length, observePolyCode_length]
  decide +kernel

theorem captured_path {base : Addr} (c : Invocation base) :
    BorrowedPhase (borrow base c.cpu).protected c.cpu (capturedCPU c.cpu) := by
  obtain ⟨events, path, _, _⟩ := captured_counted c
  exact ⟨events, path⟩

end Crypto.Ed25519.PointAdd.RISCV64
