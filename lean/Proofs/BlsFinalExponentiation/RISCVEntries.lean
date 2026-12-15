import Proofs.BlsFinalExponentiation.RISCVProductEntries
import Proofs.BlsFinalExponentiation.RISCVUnaryEntries

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.HMACSHA256 (stackRegion_valid)

variable {start : CPU} {a : BorrowScope} {l : Layout} {st : Stage} {s : CPU}

open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsFp12Frobenius.RISCV64 (aligned_offset Read Write)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (ReadWindow WriteWindow)

theorem read_window {r : Region} (valid : r.Valid) (read : Read r s.mem)
    (aligned : r.base.toNat % 8 = 0) : ReadWindow r s.mem := by
  intro off offAligned fit
  exact Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (aligned_offset (by decide : 8 ∣ 2^64) aligned offAligned),
      caller_region_read _ _ valid read _ _ fit⟩

theorem write_window {r : Region} (valid : r.Valid) (write : Write r s.mem)
    (aligned : r.base.toNat % 8 = 0) : WriteWindow r s.mem := by
  intro off offAligned fit
  exact Bool.and_eq_true_iff.mpr
    ⟨beq_iff_eq.mpr (aligned_offset (by decide : 8 ∣ 2^64) aligned offAligned),
      caller_region_write _ _ valid write _ _ fit⟩

theorem Launch.power (h : Launch start a l st s) {e : Exponent} (op : st.site.op = .power e) :
    CallReady s.pc s a (.power e) := by
  have input := h.readable (n := 3728) (by decide) h.arg0
  have dst := h.arg2 (by simp [Site.arg2, op])
  have word : s.reg 11#5 = tableBase start + BitVec.ofNat 64 e.offset := by
    simpa only [Site.arg1, op, Argument.address, Argument.base, Argument.offset, h.storage.table] using h.middle
  have result := h.readable (n := 3728) (by decide) dst
  have out := h.writable dst
  have stack := h.frame (n := 3728) (by decide)
  have pc : s.pc = (powerAnchor start).pc := by
    rw [h.pc,op]; rfl
  have linked := fun i => Linked.power pc i
  have m := h.storage.placed
  have z := h.storage.data.pow s pc
  have bound : e.offset + 8 ≤ 24 := by cases e <;> decide
  have ex : BlsFp12CyclotomicPow.RISCV64.exponentRegion s =
      slice (Region.mk (tableBase start) 24) e.offset 8 := by
    rw [BlsFp12CyclotomicPow.RISCV64.exponentRegion, word]
    rfl
  have inside : ∀ p, (BlsFp12CyclotomicPow.RISCV64.exponentRegion s).Contains p → Constant start p := by
    rw [ex]
    exact fun p hit => .exponent (slice_inside _ e.offset 8 h.storage.data.valid bound (by decide) p hit)
  have aligned : (s.reg 11#5).toNat % 8 = 0 := by
    rw [word, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, h.storage.data.aligned]
    cases e <;> decide
  have member := h.inputs.member _ op
  rw [← h.arg0] at member
  have sv := stackRegion_valid _ _ h.available
  have sa : (Crypto.HMACSHA256.stackRegion (s.reg 2#5) 3728).base.toNat % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (dvd_trans (by decide : 8 ∣ 16)
      (Nat.dvd_of_mod_eq_zero (stack_align (n := 3728) h.alignedSP (by decide))))
  have ev : (BlsFp12CyclotomicPow.RISCV64.exponentRegion s).Valid := by
    rw [ex]; exact slice_valid _ _ _ h.storage.data.valid bound (by decide)
  refine ⟨⟨{
    cpu := s, pc := rfl
    placed := ⟨fun i => m.loaded (linked i),fun i => (m.place (linked i)).executable,
      m.powerTail s pc, fun i => m.even (linked i)⟩
    placement := fun i => m.place (linked i)
    stackRAM := h.ram (n := 3728) (by decide) (by decide)
    baseRAM := input.window.ram, resultRAM := result.window.ram
    exponentRAM := by rw [ex]; exact h.storage.data.ram.offset (k := e.offset) (size := 8) bound (by decide)
    constantsRAM := z.constantsRAM, constantsAligned := z.constantsAligned
    codeValid := fun i => m.valid (linked i)
    constantsValid := z.constantsValid, stackValid := sv
    baseValid := input.window.extent, resultValid := result.window.extent
    exponentValid := ev
    stackCode := fun i => stack.image (linked i)
    stackConstants := fun i => stack.away (fun _ hit => .power pc i hit)
    stackBase := disjoint_rev input.apart
    stackResult := disjoint_rev result.apart, stackExponent := stack.away inside
    resultCode := fun i => out.image (linked i)
    resultConstants := fun i => out.away (fun _ hit => .power pc i hit)
    resultExponent := out.away inside, exponentAligned := aligned
    resultBase := h.separate dst
    readBase := read_window input.window.extent input.read input.window.aligned
    readResult := read_window result.window.extent result.read result.window.aligned
    readExponent := by
      have v := read_window (s := s) ev (fun p hit => (h.storage.tables p (inside p hit)).1)
        aligned 0 (by decide) (by change 0 + 8 ≤ 8; decide)
      simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using v
    readStack := read_window sv (h.readFrame (by decide : 3728 ≤ 3728)) sa
    readConstants := fun i => read_window (s := s) (z.constantsValid i)
      (fun p hit => (h.storage.tables p (.power pc i hit)).1) (z.constantsAligned i)
    writeStack := write_window sv stack.write sa
    writeResult := write_window result.window.extent out.write result.window.aligned
    stackAvailable := h.available, alignedStack := h.alignedSP, alignedReturn := h.returnAligned
    alignedBase := input.window.aligned, alignedResult := result.window.aligned, baseCanonical := h.canonical
    subgroup := member, identity := z.identity, modulus := z.modulus
    localMatch := z.localMatch, localAligned := z.localAligned, inverse := z.inverse
  },rfl⟩,?_⟩
  change s.mem.read64 (s.reg 11#5) = _
  rw [word]
  exact h.storage.data.exponents e

theorem Launch.ready (h : Launch start a l st s) : CallReady s.pc s a st.site.op := by
  cases op : st.site.op with
  | inverse => exact h.inverse op
  | conjugate => exact h.conjugate op
  | multiply r => exact h.multiply op
  | frobenius => exact h.frobenius op
  | power e => exact h.power op

end Crypto.BlsFinalExponentiation.RISCV64
