import Proofs.BlsFinalExponentiation.X86Grants
import Proofs.BlsFinalExponentiation.ARMUnaryEntries

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.BlsFp12Mul (whole)
open Crypto.Keccak256 (byteLength)

variable [FeatureProfile] {start : Cpu} {a : Authority} {l : Layout} {st : Stage} {s : Cpu}

theorem Placed.executable (h : Placed start s a) (i : Image) (p : Val) (hit : (text start i).Contains p) :
    canonical p = true ∧ a.executable p := by
  change (i.address start).toNat ≤ p.toNat ∧ p.toNat < (i.address start).toNat + byteLength i.bytes at hit
  let j := p.toNat - (i.address start).toNat
  have eq : i.address start + BitVec.ofNat 64 j = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show j < 2^64 by unfold j; omega)]
    rw [Nat.add_sub_of_le hit.1, Nat.mod_eq_of_lt p.isLt]
  exact eq ▸ (h.execute i).code j (by unfold j; omega)

theorem Launch.conjugate (h : Launch start a l st s) (op : st.site.op = .conjugate) :
    CallReady s.rip s a .conjugate := by
  have pc : s.rip = (conjugateAnchor start).rip := by rw [h.pc,callee,op,Op.x86Delta]; rfl
  have t := h.storage.data.conj s pc
  have images (i : BlsFp12Conjugate.X86_64.Image) :
      BlsFp12Conjugate.X86_64.codeRegion s i = text start (.conjugate i) := by
    unfold BlsFp12Conjugate.X86_64.codeRegion
    rw [conjugate_image_address start s pc i]
    rfl
  have bound : 192 ≤ 3560 := by decide
  have dst : s.regs.get .rsi = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have src := h.readable bound h.arg0
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  refine ⟨{
    cpu := s, authority := a, pc := rfl
    boundary := ⟨h.live,t.callTarget,t.childTargets,t.childLinks,t.resumeCanonical,h.returnCanonical,
      src.valid,out.valid,stackRegion_valid _ _ (bound.trans h.available),h.validLink,t.constantsValid,
      h.separate dst,disjoint_rev src.apart,disjoint_rev out.apart,h.stackLink bound,
      frame.away (fun _ hit => .conjugate pc hit),h.outputLink dst,write.away (fun _ hit => .conjugate pc hit),
      ARM64.halves h.canonical,t.modulus⟩
    images := fun i => by rw [conjugate_image_address start s pc i]; exact h.storage.placed.image (.conjugate i)
    executable := fun i => by rw [images i]; exact h.storage.placed.executable _
    allowed := ⟨src.read,write.write,h.readFrame bound,frame.write,h.readLink,
      fun p hit => h.storage.tables p (.conjugate pc hit)⟩
    codeExtent := fun i => by rw [images i]; exact h.storage.code _
    separateResult := fun i => by rw [images i]; exact write.image _
    separateStack := fun i => by rw [images i]; exact frame.image _
    stackAligned := h.alignedSP, resultAligned := out.aligned, leftAligned := src.aligned
    poolAligned := t.poolAligned
  },rfl,rfl⟩

theorem Launch.frobenius (h : Launch start a l st s) (op : st.site.op = .frobenius) :
    CallReady s.rip s a .frobenius := by
  have pc : s.rip = (frobeniusAnchor start).rip := by
    rw [h.pc,callee,op,Op.x86Delta]
    cases hasADX <;> rfl
  have t := h.storage.data.frob s pc
  have images (i : BlsFp12Frobenius.X86_64.Image) : i.region s.rip = text start (.frobenius i) := by
    unfold BlsFp12Frobenius.X86_64.Image.region
    rw [frobenius_image_address start s pc i]
    rfl
  have bound : 472 ≤ 3560 := by decide
  have dst : s.regs.get .rsi = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have src := h.readable bound h.arg0
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  refine ⟨{
    cpu := s, authority := a, pc := rfl, live := h.live
    placed := fun i => by rw [frobenius_image_address start s pc i]; exact h.storage.placed.image (.frobenius i)
    executeImage := fun i => by rw [frobenius_image_address start s pc i]; exact ⟨(h.storage.placed.execute (.frobenius i)).code,h.storage.wx⟩
    wx := h.storage.wx
    codeValid := fun i => by rw [images i]; exact h.storage.code _
    tableValid := t.tableValid, outputValid := out.valid, inputValid := src.valid
    stackValid := stackRegion_valid _ _ (bound.trans h.available), linkValid := h.validLink
    stackCode := fun i => by rw [images i]; exact frame.image _
    stackInput := disjoint_rev src.apart, stackOutput := disjoint_rev out.apart
    stackLink := h.stackLink bound, stackTable := fun i => frame.away (fun _ hit => .frobenius pc i hit)
    outputCode := fun i => by rw [images i]; exact write.image _
    outputLink := h.outputLink dst, outputTable := fun i => write.away (fun _ hit => .frobenius pc i hit)
    placement := h.separate dst, inputRead := src.read, stackRead := h.readFrame bound
    stackWrite := frame.write, linkRead := h.readLink
    tableRead := fun i p hit => h.storage.tables p (.frobenius pc i hit)
    outputWrite := write.write, reduced := ARM64.lanes h.canonical
    powersValue := t.powersValue, offsets := t.offsets, negModulus := t.negModulus
    modulus := t.modulus, inverse := t.inverse, stackAligned := h.alignedSP
    inputAligned := src.aligned, outputAligned := out.aligned, powersAligned := t.powersAligned
    initialReturn := h.returnCanonical, negReturn := t.negReturn, mulReturn := t.mulReturn
  },rfl,rfl⟩

end Crypto.BlsFinalExponentiation.X86_64
