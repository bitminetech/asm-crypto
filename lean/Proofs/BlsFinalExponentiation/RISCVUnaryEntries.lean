import Proofs.BlsFinalExponentiation.RISCVGrants

import Proofs.BlsFinalExponentiation.ARMUnaryEntries

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Mul (whole)

variable {start : CPU} {a : BorrowScope} {l : Layout} {st : Stage} {s : CPU}

open Crypto.HMACSHA256 (stackRegion_valid)

theorem stack_align {p : Addr} {n : Nat} (aligned : p.toNat % 16 = 0) (div : n % 16 = 0) :
    (p - BitVec.ofNat 64 n).toNat % 16 = 0 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64)]
  have : n % 2^64 % 16 = 0 := by rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),div]
  omega

theorem Launch.conjugate (h : Launch start a l st s) (op : st.site.op = .conjugate) :
    CallReady s.pc s a .conjugate := by
  have pc : s.pc = (conjugateAnchor start).pc := by rw [h.pc,op]; rfl
  have t := h.storage.data.conj s pc
  have bound : 336 ≤ 3728 := by decide
  have dst : s.reg 11#5 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have src := h.readable bound h.arg0
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  have linked := fun i => Linked.conjugate pc i
  have m := h.storage.placed
  refine ⟨{
    cpu := s, pc := rfl
    boundary := ⟨m.even (linked .wrapper),h.returnAligned,
      src.window.extent,out.window.extent,stackRegion_valid _ _ (bound.trans h.available),t.constantsValid,
      h.separate dst,disjoint_rev src.apart,disjoint_rev out.apart,
      frame.away (fun _ hit => .conjugate pc hit),write.away (fun _ hit => .conjugate pc hit),
      ARM64.halves h.canonical,t.modulus⟩
    placed := ⟨fun i => m.loaded (linked i),fun i => (m.place (linked i)).executable,
      fun i => m.even (linked i)⟩
    codeExtent := fun i => m.valid (linked i)
    separateResult := fun i => write.image (linked i)
    separateStack := fun i => frame.image (linked i)
    stackAligned := stack_align (n := 336) h.alignedSP (by decide)
    resultAligned := out.window.aligned, leftAligned := src.window.aligned
    tableAligned := t.poolAligned, readableLeft := src.read
    readableTable := fun p hit => (h.storage.tables p (.conjugate pc hit)).1
    readableStack := h.readFrame bound, writableResult := write.write, writableStack := frame.write
  },rfl⟩

theorem Launch.frobenius (h : Launch start a l st s) (op : st.site.op = .frobenius) :
    CallReady s.pc s a .frobenius := by
  have pc : s.pc = (frobeniusAnchor start).pc := by rw [h.pc,op]; rfl
  have t := h.storage.data.frob s pc
  have bound : 512 ≤ 3728 := by decide
  have dst : s.reg 11#5 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have src := h.readable bound h.arg0
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  have linked := fun i => Linked.frobenius pc i
  have m := h.storage.placed
  refine ⟨{
    cpu := s, pc := rfl
    images := ⟨fun i => m.loaded (linked i),fun i => (m.place (linked i)).executable⟩
    even := fun i => m.even (linked i)
    negateAligned := t.negateAligned
    codeValid := fun i => m.valid (linked i)
    tableValid := t.tableValid, outputValid := out.window.extent, inputValid := src.window.extent
    stackValid := stackRegion_valid _ _ (bound.trans h.available)
    stackCode := fun i => frame.image (linked i)
    stackInput := disjoint_rev src.apart, stackOutput := disjoint_rev out.apart
    stackTable := fun i => frame.away (fun _ hit => .frobenius pc i hit)
    outputCode := fun i => write.image (linked i)
    outputTable := fun i => write.away (fun _ hit => .frobenius pc i hit)
    placement := h.separate dst, inputRead := src.read, stackRead := h.readFrame bound
    stackWrite := frame.write
    tableRead := fun i p hit => (h.storage.tables p (.frobenius pc i hit)).1
    outputWrite := write.write, reduced := ARM64.lanes h.canonical
    powersValue := t.powersValue, offsets := t.offsets, negModulus := t.negModulus
    modulus := t.modulus, inverse := t.inverse, stackAligned := h.alignedSP
    inputAligned := src.window.aligned, outputAligned := out.window.aligned
    powersAligned := t.powersAligned, poolAlign := t.poolAlign, returnAligned := h.returnAligned
  },rfl⟩

end Crypto.BlsFinalExponentiation.RISCV64
