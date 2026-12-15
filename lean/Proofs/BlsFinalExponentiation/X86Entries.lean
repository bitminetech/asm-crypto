import Proofs.BlsFinalExponentiation.X86ProductEntries
import Proofs.BlsFinalExponentiation.X86UnaryEntries

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.HMACSHA256 (stackRegion_valid)

variable [FeatureProfile] {start : Cpu} {a : Authority} {l : Layout} {st : Stage} {s : Cpu}

theorem Launch.power (h : Launch start a l st s) {e : Exponent} (op : st.site.op = .power e) :
    CallReady s.rip s a (.power e) := by
  have input := h.readable (n := 3560) (by decide) h.arg0
  have dst := h.arg2 (by simp [Site.arg2, op])
  have word : s.regs.get .rsi = tableBase start + BitVec.ofNat 64 e.offset := by
    simpa only [Site.arg1, op, Argument.address, Argument.base, Argument.offset, h.storage.table] using h.middle
  have result := h.readable (n := 3560) (by decide) dst
  have out := h.writable dst
  have stack := h.frame (n := 3560) (by decide)
  have pc : s.rip = (powerAnchor start).rip := by
    rw [h.pc,callee,op,Op.x86Delta]
    cases hasADX <;> rfl
  have images (i : BlsFp12CyclotomicPow.X86_64.Image) :
      BlsFp12CyclotomicPow.X86_64.text s i = text start (.power i) := by
    unfold BlsFp12CyclotomicPow.X86_64.text
    rw [power_image_address start s pc i]
    rfl
  have z := h.storage.data.pow s pc
  have bound : e.offset + 8 ≤ 24 := by cases e <;> decide
  have ex : BlsFp12CyclotomicPow.X86_64.exponentRegion s =
      slice (Region.mk (tableBase start) 24) e.offset 8 := by
    rw [BlsFp12CyclotomicPow.X86_64.exponentRegion, word]
    rfl
  have inside : ∀ p, (BlsFp12CyclotomicPow.X86_64.exponentRegion s).Contains p → Constant start p := by
    rw [ex]
    exact fun p hit => .exponent (slice_inside _ e.offset 8 h.storage.data.valid bound (by decide) p hit)
  have aligned : (s.regs.get .rsi).toNat % 8 = 0 := by
    rw [word, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, h.storage.data.aligned]
    cases e <;> decide
  have member := h.inputs.member _ op
  rw [← h.arg0] at member
  refine ⟨⟨{
    cpu := s, authority := a, pc := rfl, live := h.live
    placed := ⟨fun i => by rw [power_image_address start s pc i]; exact h.storage.placed.image (.power i),
      fun i => by rw [power_image_address start s pc i]; exact h.storage.placed.execute (.power i)⟩
    wx := h.storage.wx
    codeValid := fun i => by rw [images i]; exact h.storage.code _
    constantsValid := z.constantsValid, stackValid := stackRegion_valid _ _ h.available
    linkValid := h.validLink, baseValid := input.valid, resultValid := result.valid
    exponentValid := by rw [ex]; exact slice_valid _ _ _ h.storage.data.valid bound (by decide)
    stackCode := fun i => by rw [images i]; exact stack.image _
    stackConstants := fun i => stack.away (fun _ hit => .power pc i hit)
    stackLink := h.stackLink (by decide : 3560 ≤ 3560), stackBase := disjoint_rev input.apart
    stackResult := disjoint_rev result.apart, stackExponent := stack.away inside
    resultCode := fun i => by rw [images i]; exact out.image _
    resultConstants := fun i => out.away (fun _ hit => .power pc i hit)
    resultLink := h.outputLink dst, resultExponent := out.away inside, exponentAligned := aligned
    resultBase := h.separate dst, readBase := input.read, readResult := result.read
    readExponent := fun p hit => h.storage.tables p (inside p hit)
    readStack := h.readFrame (by decide : 3560 ≤ 3560), readLink := h.readLink
    readConstants := fun i p hit => h.storage.tables p (.power pc i hit)
    writeStack := stack.write, writeResult := out.write, stackAvailable := h.available
    squareTargets := z.squareTargets, squareLinks := z.squareLinks
    multiplyTargets := z.multiplyTargets, multiplyLinks := z.multiplyLinks
    stackAligned := h.alignedSP, returnCanonical := h.returnCanonical
    baseAligned := input.aligned, resultAligned := result.aligned, baseCanonical := h.canonical
    subgroup := member, identity := z.identity, modulus := z.modulus
    localMatch := z.localMatch, localAligned := z.localAligned, inverse := z.inverse
  },rfl,rfl⟩,?_⟩
  change s.mem.readSize .q (s.regs.get .rsi) = _
  rw [word]
  exact h.storage.data.exponents e

theorem Launch.ready (h : Launch start a l st s) : CallReady s.rip s a st.site.op := by
  cases op : st.site.op with
  | inverse => exact h.inverse op
  | conjugate => exact h.conjugate op
  | multiply r => exact h.multiply op
  | frobenius => exact h.frobenius op
  | power e => exact h.power op

end Crypto.BlsFinalExponentiation.X86_64
