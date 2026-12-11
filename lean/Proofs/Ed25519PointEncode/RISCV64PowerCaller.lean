import Proofs.Ed25519PointEncode.RISCV64PowerMemory
import Proofs.Ed25519FePow.RISCV64Equal

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Ed25519.PointEncode.ARM64 (alignedOffset)
open Crypto.Ed25519.PublicKey.RISCV64 (forwardEven)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.ARM64.Imported (caller_region_contains_offset)

local notation "Pow" => Crypto.Ed25519.FePow.RISCV64.Call
local notation "childStack" => Crypto.Ed25519.FePow.RISCV64.stackRegion
local notation "childInput" => Crypto.Ed25519.FePow.RISCV64.inputRegion
local notation "childOutput" => Crypto.Ed25519.FePow.RISCV64.outputRegion
local notation "childExponent" => Crypto.Ed25519.FePow.RISCV64.exponentRegion
local notation "childCode" => Crypto.Ed25519.FePow.RISCV64.entryRegion
local notation "childMul" => Crypto.Ed25519.FePow.RISCV64.multiplierRegion

theorem powerStackNatural {base : Addr} (c : Invocation base) :
    ((powerEntry c.cpu).reg 2#5).toNat = (c.cpu.reg 2#5).toNat - 208 := by
  rw [powerEntryStack, BitVec.toNat_sub_of_le (show 208#64 ≤ c.cpu.reg 2#5 from by
    have := c.stackFits
    change 208 ≤ (c.cpu.reg 2#5).toNat
    omega)]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
def powerCaller {base : Addr} (c : Invocation base) : Pow (powerBase base) := by
  let u := powerEntry c.cpu
  have inside (p : Addr) := powerAreasContained c p
  have childRead (p : Addr) :
      (childCode (powerBase base)).Contains p ∨ (childMul (powerBase base)).Contains p ∨
        (childInput u).Contains p ∨ (childExponent u).Contains p → readFootprint base c.cpu p := by
    rintro (wrapper | mul | input | exponent)
    · exact .inr (.inl wrapper)
    · exact .inr (.inr (.inl mul))
    · exact .inr (.inr (.inr (.inr (.inr ((inside p).2.2 input)))))
    · rw [show u = powerEntry c.cpu from rfl, powerExponentIdentity c] at exponent
      exact .inr (.inr (.inr (.inr (.inl exponent))))
  have disjoint {r t : Region} (inStack : ∀ p, r.Contains p → (stackRegion c.cpu).Contains p)
      (inRead : ∀ p, t.Contains p → readFootprint base c.cpu p) : r.Disjoint t :=
    fun p hit => c.stackShared p (inStack p hit.1) (inRead p hit.2)
  have stack p : (childStack u).Contains p → (stackRegion c.cpu).Contains p := (inside p).1
  have output p : (childOutput u).Contains p → (stackRegion c.cpu).Contains p := (inside p).2.1
  have wrapper p h := childRead p (.inl h)
  have mul p h := childRead p (.inr (.inl h))
  have input p h := childRead p (.inr (.inr (.inl h)))
  have exponent p h := childRead p (.inr (.inr (.inr h)))
  have outArea : ByteArea u (childOutput u).base 32 := by
    change ByteArea (powerEntry c.cpu) (childOutput (powerEntry c.cpu)).base 32
    rw [powerOutputSlice]
    exact powerArea c (c.stack.slice 272 32 (by decide) (by decide) (by decide))
  have textAddr : powerBase base + 400#64 = multiplyBase base := by
    simp only [powerBase, multiplyBase, BitVec.add_assoc]
    rfl
  refine {
    cpu := u
    entry := powerEntryPC c
    even := forwardEven base powerOffset c.even (by decide)
    text := powerText c c.power
    multiplier := textAddr.symm ▸ powerText c c.multiply
    stack := ?_
    stackAligned := ?_
    stackFits := ?_
    inputRAM := ?_
    exponentRAM := (powerExponentIdentity c).symm ▸ c.exponentRAM
    outputRAM := outArea.ram
    inputAligned := ?_
    exponentAligned := (powerExponentIdentity c).symm ▸ c.exponentAligned
    outputAligned := outArea.aligned
    exponentFits := ?_
    returnEven := ?_
    stackInput := disjoint stack input
    stackExponent := disjoint stack exponent
    stackOutput := powerWritableDisjoint c
    stackCode := disjoint stack wrapper
    stackMultiplier := disjoint stack mul
    outputInput := disjoint output input
    outputExponent := disjoint output exponent
    outputCode := disjoint output wrapper
    outputMultiplier := disjoint output mul
    inputRead := fun p h => powerCanRead c (c.inputRead p ((inside p).2.2 h))
    exponentRead := fun p h => powerCanRead c (c.exponentRead p ((powerExponentIdentity c) ▸ h))
    outputWrite := ?_ }
  · change ByteArea (powerEntry c.cpu) (childStack (powerEntry c.cpu)).base 272
    rw [powerStackIdentity]
    simpa only [Crypto.Ed25519.PointEncode.ARM64.slice, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      powerArea c (c.stack.slice 0 272 (by decide) (by decide) (by decide))
  · change ((powerEntry c.cpu).reg 2#5).toNat % 16 = 0
    rw [powerStackNatural c]
    have fit := c.stackFits
    have aligned := c.stackAligned
    omega
  · change 272 ≤ ((powerEntry c.cpu).reg 2#5).toNat
    rw [powerStackNatural c]
    have fit := c.stackFits
    omega
  · change Crypto.RISCV64.SailPort.RAMWindow (childInput (powerEntry c.cpu)).base 32
    rw [powerInputSlice]
    exact c.inputRAM.offset (by decide : 64 + 32 ≤ 128) (by decide)
  · change (childInput (powerEntry c.cpu)).base.toNat % 8 = 0
    rw [powerInputSlice]
    exact alignedOffset _ _ c.inputAligned (by decide)
  · change EthLib.Base.ByteOrder.ofLE (Crypto.Ed25519.FePow.RISCV64.fieldAt
      (powerEntry c.cpu) (childExponent (powerEntry c.cpu)).base) < 2 ^ 255
    rw [powerExponentIdentity c]
    unfold Crypto.Ed25519.FePow.RISCV64.fieldAt
    rw [powerExponentWords c, c.literal, inverseExponent_value]
    decide
  · change ((powerEntry c.cpu).reg 1#5).toNat % 2 = 0
    rw [powerEntryLink c]
    exact forwardEven base 50 c.even (by decide)
  · intro p h
    let area := childOutput u
    let offset := p.toNat - area.base.toNat
    have span : area.base.toNat ≤ p.toNat ∧ p.toNat < area.base.toNat + 32 := h
    have fit : offset < 32 := by dsimp [offset]; omega
    have address : p = area.base + BitVec.ofNat 64 offset := by
      exact (Crypto.ARM64.Imported.address_reconstruct _ _).symm.trans (by
        rw [BitVec.toNat_sub_of_le (show area.base ≤ p from span.1)])
    rw [address]
    exact outArea.write offset fit

theorem runPower {base : Addr} (c : Invocation base)
    (env : (powerCaller c).Environment) :
    ∃ out events, Crypto.Ed25519.FePow.RISCV64.scheduled (powerCaller c) env events out ∧
      events.length ≤ Crypto.Ed25519.FePow.RISCV64.instructionBound ∧
      Crypto.Ed25519.FePow.RISCV64.Result (powerCaller c) out := by
  have complete : Crypto.Ed25519.FePow.RISCV64.specification.Complete :=
    Crypto.Ed25519.FePow.RISCV64.ed25519_fe_pow.equal.referenceAndSafety
  obtain ⟨out, events, run, bound, result, _⟩ := complete (powerCaller c) env
  exact ⟨out, events, run, bound, result⟩

end Crypto.Ed25519.PointEncode.RISCV64
