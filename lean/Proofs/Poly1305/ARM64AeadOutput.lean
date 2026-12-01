import Proofs.Poly1305.ARM64AeadTag

namespace Crypto.Poly1305.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (EncodedByteList copy_offset_distance regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_word writeWords_outside)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (ByteList ChaCha20AeadResult)
open EthLib.Base (packBytes)
open EthLib.Cryptography.ChaCha20Poly1305 (Tag poly1305 poly1305Key macData)

def aeadReference {base mode} (call : AeadInvocation base mode) : ChaCha20AeadResult :=
  mode.reference call.key call.nonce call.text call.aad call.capacity

def aeadResultExtent (result : ChaCha20AeadResult) : Nat :=
  match result with
  | .ok value => 24 + value.bytes.size
  | _ => 0

structure AeadExitReady {base mode} (call : AeadInvocation base mode) (out : Arm64.State) : Prop where
  pc : out.pc = (aeadRoutine mode).address base + aeadFinishOffset mode
  stack : out.sp = aeadWorkspace call.cpu
  live : out.status = .Running
  status : (aeadReference call).status = some (out.readReg64 .x0).toNat
  output : ∀ value, (aeadReference call).output = some value →
    value.WellFormed ∧ EncodedByteList out.mem (call.cpu.readReg64 .x4) value
  frame : ∀ p, 448 ≤ (p - (aeadStack call.cpu).base).toNat →
    aeadResultExtent (aeadReference call) ≤ (p - call.cpu.readReg64 .x4).toNat →
    out.mem.cells p = call.cpu.mem.cells p
  saved : ∀ i : Fin 12, out.mem.read64 (call.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) =
    call.cpu.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i.val)

theorem capacity_untouched {base mode} (call : AeadInvocation base mode) (i : Nat) (hi : i < call.capacity) :
    448 ≤ (call.cpu.readReg64 .x4 + BitVec.ofNat 64 i - (aeadStack call.cpu).base).toNat := by
  apply caller_outside_delta _ call.stackExtent
  intro h
  exact call.stackOutput _ ⟨h, caller_region_contains_offset _ call.outputExtent i hi⟩

theorem stack_exterior_output {base mode} (call : AeadInvocation base mode) (i : Nat) (hi : i < 448) :
    call.capacity ≤ ((aeadStack call.cpu).base + BitVec.ofNat 64 i - call.cpu.readReg64 .x4).toNat := by
  apply caller_outside_delta _ call.outputExtent
  intro h
  exact call.stackOutput _ ⟨caller_region_contains_offset _ call.stackExtent i hi, h⟩

theorem aead_output_canWrite {base mode s trace} (call : AeadInvocation base mode)
    (run : AeadReplay base call.cpu trace s) (i n : Nat) (fits : i + n ≤ call.capacity) :
    s.mem.canWrite (call.cpu.readReg64 .x4 + BitVec.ofNat 64 i) n = true := by
  rw [run.keeps_write]
  exact caller_region_write _ _ call.outputExtent call.outputWrite i n fits

theorem header_words (m : Arm64.Memory) (p n : Word) :
    aeadOutputHeader m p n =
      writeWords m (p + 8#64) (fun i => if i = 0 then 24#64 else n) 2 := by
  simp only [aeadOutputHeader, writeWords, Nat.reduceMul, BitVec.add_zero, if_pos rfl, if_neg (by decide : 1 ≠ 0),
    BitVec.add_assoc]
  rfl

theorem output_header_words (m : Arm64.Memory) (p n : Word) :
    (aeadOutputHeader m p n).read64 (p + 8#64) = 24#64 ∧
    (aeadOutputHeader m p n).read64 (p + 16#64) = n := by
  rw [header_words]
  have first := writeWords_word m (p + 8#64) (fun i => if i = 0 then 24#64 else n) 2 0 (by decide) (by decide)
  have second := writeWords_word m (p + 8#64) (fun i => if i = 0 then 24#64 else n) 2 1 (by decide) (by decide)
  constructor
  · simpa using first
  · simpa only [Nat.reduceMul, BitVec.add_assoc, BitVec.reduceAdd, if_neg (by decide : 1 ≠ 0)] using second

theorem header_frame (m : Arm64.Memory) (p n a : Word) (away : 16 ≤ (a - (p + 8#64)).toNat) :
    (aeadOutputHeader m p n).cells a = m.cells a := by
  rw [header_words]
  exact writeWords_outside _ _ _ 2 _ away

theorem output_layout (capacity : Nat) (bytes : ByteArray) (fits : 24 + bytes.size ≤ capacity) :
    (⟨capacity, 24, bytes⟩ : ByteList).WellFormed := by
  change 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ capacity ∧ bytes.size ≤ capacity - 24
  exact ⟨by decide, by decide, by omega, by omega⟩

theorem encoded_output_header (m : Arm64.Memory) (p : Word) (capacity : Nat) (bytes : ByteArray)
    (cap : m.read64 p = BitVec.ofNat 64 capacity) (countFits : 24 + bytes.size < 2 ^ 64)
    (payload : messageAt m (p + 24#64) bytes.size = bytes) :
    EncodedByteList (aeadOutputHeader m p (BitVec.ofNat 64 bytes.size)) p ⟨capacity, 24, bytes⟩ := by
  have kept (i : Nat) (hi : i < bytes.size) (small : 24 + i < 2 ^ 64) :
      16 ≤ (p + BitVec.ofNat 64 (24 + i) - (p + 8#64)).toNat := by
    rw [bv_add_sub_add_left]
    change 16 ≤ (2 ^ 64 - 8 + ((24 + i) % 2 ^ 64)) % 2 ^ 64
    rw [Nat.mod_eq_of_lt small]
    omega
  obtain ⟨offset, count⟩ := output_header_words m p (BitVec.ofNat 64 bytes.size)
  have size : (aeadOutputHeader m p (BitVec.ofNat 64 bytes.size)).read64 p = BitVec.ofNat 64 capacity := by
    apply (read64_eq_of_cells p ?_).trans cap
    intro j
    apply header_frame
    rw [bv_add_sub_add_left]
    change 16 ≤ (2 ^ 64 - 8 + j.val % 2 ^ 64) % 2 ^ 64
    have := j.isLt
    rw [Nat.mod_eq_of_lt (by omega : j.val < 2 ^ 64)]
    omega
  refine ⟨size, offset, count, ?_⟩
  intro i
  have inside : i.val < bytes.size := i.isLt
  have fit : 24 + i.val < 2 ^ 64 := by omega
  change (aeadOutputHeader m p (BitVec.ofNat 64 bytes.size)).read8
    (p + BitVec.ofNat 64 (24 + i.val)) = (bytes[i.val]!).toBitVec
  rw [read8_of_cell _ (header_frame _ _ _ _ (kept i.val inside fit))]
  have left : i.val < (messageAt m (p + 24#64) bytes.size).size := by simpa using inside
  have eq := congrArg (fun b : ByteArray => b[i.val]!) payload
  change (messageAt m (p + 24#64) bytes.size)[i.val]! = bytes[i.val]! at eq
  rw [getElem!_pos (messageAt m (p + 24#64) bytes.size) i.val left, messageAt_get, BitVec.add_assoc, ← BitVec.ofNat_add] at eq
  exact congrArg UInt8.toBitVec eq

end Crypto.Poly1305.ARM64
