import Proofs.AES128GHASH.ARM64.InnerWide
import Proofs.AES128GHASH.ARM64.Outer

namespace AES128GHASH.ARM64

open Crypto.ARM64.Imported (runDecoded)

theorem xor2_pack (a b : Limbs) : (XOR2 a b).pack = a.pack ^^^ b.pack :=
  (BitVec.xor_append (x₁ := a.high) (x₂ := b.high) (y₁ := a.low) (y₂ := b.low)).symm

def runBlock (s : Arm64.State) : Arm64.State :=
  runDecoded saveProduct (runMultiply (runDecoded prepareFull s) 128)

attribute [local irreducible] runMultiply

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem run_block_effect (s : Arm64.State) (read : readPair s (s.readReg64 .x2))
    (constant : hasReduction s) :
    let out := runBlock s
    (rolling out).pack = mul ((rolling s).pack ^^^ (limbsAt s.mem (s.readReg64 .x2)).pack) (key s).pack ∧
    key out = key s ∧ hasReduction out ∧ HeaderFrame s out ∧
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc - 48#64 ∧
    out.readReg64 .x2 = s.readReg64 .x2 + 16#64 ∧ count out = count s - 16#64 := by
  let ready := runDecoded prepareFull s
  let product := runMultiply ready 128
  obtain ⟨x, readyKey, z0, z1, v0, v1, ticks, k, sp, mem, live, pc, abi, cursor, rest⟩ :=
    prepare_effect s read
  have known : hasReduction ready := k.trans constant
  have zero : (limbsState ready).sum = ⟨0, 0⟩ := by
    change Limbs.mk (ready.readReg64 .x8) (ready.readReg64 .x9) = _
    rw [show ready.readReg64 .x8 = _ from z0, show ready.readReg64 .x9 = _ from z1]
    rfl

  have factor : (limbsState ready).factor = key s := by
    change Limbs.mk (ready.readReg64 .x10) (ready.readReg64 .x11) = _
    rw [show ready.readReg64 .x10 = s.readReg64 .x6 from v0, show ready.readReg64 .x11 = s.readReg64 .x7 from v1]
    rfl
  have hash := multiply_product ready known ticks zero
  change (limbsState product).sum.pack = _ at hash
  rw [show (limbsState ready).input = XOR2 (rolling s) (limbsAt s.mem (s.readReg64 .x2)) from x,
    xor2_pack, factor] at hash
  obtain ⟨_, _, prodMem, prodSP, prodLive, prodPC, prodK, p0, p1, p2, p3, p6, p7, pl⟩ :=
    multiply_effect ready known 128 128 (by decide) (by decide) ticks
  obtain ⟨saved, savedKey, savedK, savedSP, savedMem, savedLive, savedPC, savedABI, savedCursor, savedRest⟩ :=
    save_effect product
  have productFrame : HeaderFrame ready product := ⟨p0, p1, pl⟩
  have keyFrame : key product = key ready := by
    change Limbs.mk (product.readReg64 .x6) (product.readReg64 .x7) =
      Limbs.mk (ready.readReg64 .x6) (ready.readReg64 .x7)
    rw [p6, p7]
  refine ⟨(congrArg Limbs.pack saved).trans hash, savedKey.trans (keyFrame.trans readyKey),
    savedK.trans prodK, abi.trans (productFrame.trans savedABI),
    savedMem.trans (prodMem.trans mem), savedSP.trans (prodSP.trans sp), savedLive.trans (prodLive.trans live),
    ?_, savedCursor.trans (p2.trans cursor), savedRest.trans (p3.trans rest)⟩
  change (runDecoded saveProduct product).pc = _
  rw [savedPC, show product.pc = _ from prodPC, show ready.pc = _ from pc]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

#print axioms run_block_effect
end AES128GHASH.ARM64
