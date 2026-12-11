import Proofs.Ed25519PointEncode.RISCV64Finish

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey (setSignBit)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word read64_eq_of_cells)
open Crypto.ARM64.Imported (write64_cells_outside)

private theorem belowHigh (base : Addr) (i : Fin 3) (j : Fin 8) :
    8 ≤ (base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (base + 24#64)).toNat := by
  have shift (a b c : Addr) : a + b - (a + c) = b - c := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      a + b = b + a := BitVec.add_comm _ _
      _ = (b - c + c) + a := by rw [BitVec.sub_add_cancel]
      _ = b - c + (a + c) := by ac_rfl
  rw [BitVec.add_assoc, shift]
  exact (by decide +kernel : ∀ (i : Fin 3) (j : Fin 8),
    8 ≤ (BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - 24#64).toNat) i j

attribute [local irreducible] encodedPointStored

set_option maxRecDepth 12000 in
theorem finishWords (s : CPU) (sep : CopySeparation s) :
    memoryWords (encodedPointStored s) (s.reg 8#5) = setSignBit (encodeXLimb s) (encodeYLimb s) := by
  let out := encodedPointStored s
  let dst := s.reg 8#5
  let result := setSignBit (encodeXLimb s) (encodeYLimb s)
  have stored (i : Fin 3) : out.mem.read64 (dst + BitVec.ofNat 64 (8 * i.val)) = outputWord s i.val := by
    rw [show out.mem = _ from finishMemory s sep]
    calc
      _ = (writeWords s.mem dst (outputWord s) 4).read64 (dst + BitVec.ofNat 64 (8 * i.val)) := by
        apply read64_eq_of_cells
        intro j
        exact write64_cells_outside _ _ _ _ (belowHigh dst i j)
      _ = _ := writeWords_word _ _ _ 4 i.val (Nat.lt_trans i.isLt (by decide)) (by decide)
  have low : out.mem.read64 dst = result.low := by
    simpa [outputWord, encodeYLimb, memoryWords, result, setSignBit] using stored ⟨0, by decide⟩
  have midLow : out.mem.read64 (dst + 8) = result.midLow := stored ⟨1, by decide⟩
  have midHigh : out.mem.read64 (dst + 16) = result.midHigh := stored ⟨2, by decide⟩
  have high : out.mem.read64 (dst + 24) = result.high := by
    rw [show out.mem = _ from finishMemory s sep]
    have word := writeWords_word (writeWords s.mem dst (outputWord s) 4) (dst + 24#64)
      (fun _ => result.high) 1 0 (by decide) (by decide)
    simpa [writeWords] using word
  change (⟨out.mem.read64 dst, out.mem.read64 (dst + 8), out.mem.read64 (dst + 16),
    out.mem.read64 (dst + 24)⟩ : Crypto.X25519.Add.Words) = result
  rw [low, midLow, midHigh, high]

structure FinishTail {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base + 88#64
  status : s.reg 10#5 = 0#64
  stack : s.reg 2#5 = c.cpu.reg 2#5 - 208#64
  destination : s.reg 8#5 = (outputRegion c.cpu).base

theorem FinishTail.separation {base : Addr} {c : Invocation base} {s : CPU}
    (tail : FinishTail c s) (stackValid : (stackRegion c.cpu).Valid)
    (outputValid : (outputRegion c.cpu).Valid) : CopySeparation s := by
  intro i j
  rw [tail.stack, tail.destination]
  let p := c.cpu.reg 2#5 - 208#64 + 32#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have inStack : (stackRegion c.cpu).Contains p := by
    have addr : p = (stackRegion c.cpu).base + BitVec.ofNat 64 (304 + 8 * i.val + j.val) := by
      dsimp [p, stackRegion]
      rw [BitVec.ofNat_add, BitVec.ofNat_add]
      bv_omega
    rw [addr]
    apply caller_region_contains_offset _ stackValid
    change 304 + 8 * i.val + j.val < 480
    have := i.isLt
    have := j.isLt
    omega
  exact caller_outside_delta _ outputValid p (fun hit => c.stackOutput p ⟨inStack, hit⟩)

theorem FinishTail.words {base : Addr} {c : Invocation base} {s : CPU}
    (tail : FinishTail c s) (stackValid : (stackRegion c.cpu).Valid)
    (outputValid : (outputRegion c.cpu).Valid) :
    memoryWords (encodedPointStored s) (outputRegion c.cpu).base =
      setSignBit (encodeXLimb s) (encodeYLimb s) := by
  rw [← tail.destination]
  exact finishWords s (tail.separation stackValid outputValid)

end Crypto.Ed25519.PointEncode.RISCV64
