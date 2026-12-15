import Proofs.Secp256k1PointDouble.X86Grants
import Proofs.P256PointLoad.ARMResources

namespace Crypto.Secp256k1.PointDouble.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (fieldRead MulFootprints)
open Crypto.P256.ModMul.X86_64 (stackRegion scratchRegion linkRegion resultRegion leftRegion rightRegion tableRegion)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

theorem byte_cells (left right : Mem) (p : Val) (same : left.read p = right.read p) :
    (byteView left).cells p = (byteView right).cells p := by
  change (Arm64.Memory.ofFn left.read).cells p = (Arm64.Memory.ofFn right.read).cells p
  simp [Arm64.Memory.ofFn, same]

def modulusRegion (s : Cpu) : Region := ⟨s.regs.get .r15, 40⟩
def childFrame (s : Cpu) : Region := ⟨(callScratch s).base, 56⟩

structure Resources (base : Val) (rights : Authority) (s : Cpu) : Prop where
  geometry : SlotGeometry s
  windows : DataWindows rights s
  childValid : (childFrame s).Valid
  scratchValid : (callScratch s).Valid
  linkValid : (callLink s).Valid
  childSlots : ∀ j : Slot, (childFrame s).Disjoint (slotRegion s j)
  scratchSlots : ∀ j : Slot, (callScratch s).Disjoint (slotRegion s j)
  linkSlots : ∀ j : Slot, (callLink s).Disjoint (slotRegion s j)
  scratchModulus : (callScratch s).Disjoint (modulusRegion s)
  modulusValid : (modulusRegion s).Valid
  modulusSeparate : ∀ j : Slot, j.val ≠ 9 → (slotRegion s j).Disjoint (modulusRegion s)
  modulusReadonly : ∀ p, (modulusRegion s).Contains p → ¬rights.writable p
  modulus : (readLimbs (byteView s.mem) (s.regs.get .r15)).value = prime
  inverseWord : (s.mem.readSize .q (s.regs.get .r15 + 32#64)).toNat = 0xd838091dd2253531
  parent : Crypto.X86_64.FieldReplay.loaded image base s
  parentExec : CodeAuthority image base rights
  child : ∀ kind : FieldOp, Crypto.X86_64.LocalReplay.loaded (fieldImage kind)
    (base + BitVec.ofInt 64 (target kind)) s
  childExec : ∀ kind : FieldOp, CodeAuthority (fieldImage kind) (base + BitVec.ofInt 64 (target kind)) rights
  canonical : ∀ i : CallIndex, canonical (branchTarget base i) = true ∧
    canonical (base + BitVec.ofNat 64 (linkOffset i)) = true

private theorem child_layout {base : Val} {i : CallIndex} {s : Cpu}
    (entering : Entered base i s (entered i s)) :
    stackRegion (entered i s) = childFrame s ∧
      scratchRegion (entered i s) = callScratch s ∧ linkRegion (entered i s) = callLink s := by
  have scratch : scratchRegion (entered i s) = callScratch s := by
    unfold scratchRegion callScratch Crypto.HMACSHA256.X86_64.savedBase
    rw [entering.stack, BitVec.sub_sub]
    rfl
  have stack : stackRegion (entered i s) = childFrame s := by
    unfold stackRegion childFrame callScratch Crypto.HMACSHA256.X86_64.savedBase
    rw [entering.stack, BitVec.sub_sub]
    rfl
  have link : linkRegion (entered i s) = callLink s := by
    unfold linkRegion callLink
    rw [entering.stack]
  exact ⟨stack, scratch, link⟩

theorem child_stack {base : Val} {rights : Authority} {i : CallIndex} {s : Cpu}
    (entering : Entered base i s (entered i s)) (work : Resources base rights s) : ChildStack i s := by
  obtain ⟨_, scratch, link⟩ := child_layout entering
  exact ⟨link.symm ▸ work.linkValid, fun j => link.symm ▸ work.linkSlots j,
    fun _ => scratch.symm ▸ work.scratchValid, fun _ j => scratch.symm ▸ work.scratchSlots j⟩

private theorem geometry {base : Val} {rights : Authority} {i : CallIndex} {s : Cpu}
    (entering : Entered base i s (entered i s)) (work : Resources base rights s) :
    MulFootprints (reordered (entered i s)) := by
  let child := reordered (entered i s)
  have stack : stackRegion child = childFrame s := (child_layout entering).1
  have scratch : scratchRegion child = callScratch s := (child_layout entering).2.1
  have result : resultRegion child = slotRegion s (operation i).dst :=
    congrArg (fun addr => Region.mk addr 32) entering.output
  have lhs : leftRegion child = slotRegion s (operation i).left :=
    congrArg (fun addr => Region.mk addr 32) entering.left
  have rhs : rightRegion child = slotRegion s (operation i).right :=
    congrArg (fun addr => Region.mk addr 32) entering.right
  have table : tableRegion child = modulusRegion s :=
    congrArg (fun addr => Region.mk addr 40) entering.modulus
  exact ⟨stack.symm ▸ work.childValid, scratch.symm ▸ work.scratchValid,
    result.symm ▸ work.geometry.valid _, lhs.symm ▸ work.geometry.valid _, rhs.symm ▸ work.geometry.valid _,
    table.symm ▸ work.modulusValid, stack.symm ▸ result.symm ▸ work.childSlots _,
    scratch.symm ▸ lhs.symm ▸ work.scratchSlots _, scratch.symm ▸ rhs.symm ▸ work.scratchSlots _,
    scratch.symm ▸ table.symm ▸ work.scratchModulus⟩

theorem derive_inputs {base : Val} {rights : Authority} {i : CallIndex} {s : Cpu}
    (entering : Entered base i s (entered i s)) (work : Resources base rights s)
    (tableUnchanged : ∀ p, ¬rights.writable p → (entered i s).mem.read p = s.mem.read p)
    (left : values s (operation i).left < prime) (right : values s (operation i).right < prime) :
    fieldInputs (operation i).kind (entered i s) ∧ (fieldRead (entered i s) .rdx).value = prime := by
  let child := entered i s
  have stable (p : Val) (inTable : (modulusRegion s).Contains p) :
      (byteView child.mem).cells p = (byteView s.mem).cells p :=
    byte_cells _ _ _ (tableUnchanged p (work.modulusReadonly p inTable))
  have words := Crypto.P256.PointLoad.read_limbs_on work.modulusValid stable 0 (by change 0 + 32 ≤ 40; decide)
  have inv := Crypto.P256.PointLoad.read_word_on work.modulusValid stable 32 (by change 32 + 8 ≤ 40; decide)
  have primeWord : (fieldRead child .rdx).value = prime := by
    rw [shape_read, entering.modulus]
    have keep : readLimbs (byteView child.mem) (s.regs.get .r15) =
        readLimbs (byteView s.mem) (s.regs.get .r15) := by
      simpa only [modulusRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using words
    rw [keep]
    exact work.modulus
  have inverse : (child.mem.readSize .q (child.regs.get .rdx + 32#64)).toNat = 0xd838091dd2253531 := by
    rw [entering.modulus, byteView_read64]
    change (byteView child.mem).read64 (s.regs.get .r15 + 32#64) = _ at inv
    rw [inv, ← byteView_read64]
    exact work.inverseWord
  have nativeLhs : (fieldRead child .rdi).value < (fieldRead child .rdx).value := by
    rw [primeWord, shape_read, entering.left, call_keeps entering work.geometry (child_stack entering work)]
    exact left
  have nativeRhs : (fieldRead child .rsi).value < (fieldRead child .rdx).value := by
    rw [primeWord, shape_read, entering.right, call_keeps entering work.geometry (child_stack entering work)]
    exact right
  have canonicalLink : canonical (child.mem.readSize .q (child.regs.get .rsp)) = true := by
    rw [entering.link]
    exact (work.canonical i).2
  have writable : ∀ j : CallIndex, (operation j).dst.val ≠ 9 := by decide +kernel
  have nearMod (iWord : Fin 32) : 32 ≤ (child.regs.get .rdx + BitVec.ofNat 64 iWord.val - child.regs.get .rcx).toNat := by
    have inside := caller_region_contains_offset _ work.modulusValid iWord.val (by change iWord.val < 40; omega)
    rw [entering.modulus, entering.output]
    exact caller_outside_delta _ (work.geometry.valid _) _
      (fun hit => work.modulusSeparate _ (writable i) _ ⟨hit, inside⟩)
  have nearLink (iWord : Fin 8) : 32 ≤ (child.regs.get .rsp + BitVec.ofNat 64 iWord.val - child.regs.get .rcx).toNat := by
    rw [entering.stack, entering.output]
    have inside := caller_region_contains_offset _ work.linkValid iWord.val (by change iWord.val < 8; omega)
    exact caller_outside_delta _ (work.geometry.valid _) _
      (fun hit => work.linkSlots _ _ ⟨inside, hit⟩)
  have leaf : LeafOperands child := ⟨entering.live, nativeLhs, nativeRhs, nearMod, nearLink, canonicalLink⟩
  refine ⟨?_, primeWord⟩
  cases kind : (operation i).kind with
  | add | sub => exact leaf
  | mul =>
    refine ⟨geometry entering work, nativeRhs, ?_⟩
    rw [primeWord, inverse]
    constructor <;> decide +kernel

end Crypto.Secp256k1.PointDouble.X86_64
