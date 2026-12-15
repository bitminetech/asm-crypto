import Proofs.Ed25519ScalarMul.X86Path
import Proofs.Secp256k1PointDouble.X86Abi
import Proofs.Secp256k1PointDouble.X86Trace
import Proofs.P256PointLoad.X86FieldGrants

namespace Crypto.Secp256k1.PointDouble.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.P256.PointLoad.X86_64 (fieldRead mul_inputs)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

structure DataWindows (a : Authority) (s : Cpu) : Prop where
  slotsRead : ∀ (j : Slot) off width, off + width ≤ 32 →
    DataPermitted a ⟨false, argumentAddress s j + BitVec.ofNat 64 off, width⟩
  slotsWrite : ∀ (j : Slot) off width, j.val ≠ 9 → off + width ≤ 32 →
    DataPermitted a ⟨true, argumentAddress s j + BitVec.ofNat 64 off, width⟩
  modulusRead : ∀ off width, off + width ≤ 40 →
    DataPermitted a ⟨false, s.regs.get .r15 + BitVec.ofNat 64 off, width⟩
  scratchRead : ∀ off, off + 8 ≤ 48 →
    DataPermitted a ⟨false, (callScratch s).base + BitVec.ofNat 64 off, 8⟩
  scratchWrite : ∀ off, off + 8 ≤ 48 →
    DataPermitted a ⟨true, (callScratch s).base + BitVec.ofNat 64 off, 8⟩
  linkRead : DataPermitted a ⟨false, (callLink s).base, 8⟩
  linkWrite : DataPermitted a ⟨true, (callLink s).base, 8⟩

private theorem lift_leaf_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.Ed25519.ScalarAdd.X86_64.DataGrants a ops s) : Crypto.X86_64.LocalReplay.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.Ed25519.ScalarAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (leaf_accesses s i kind).trans seen, allowed⟩, ih checked.2 tail⟩

theorem derive_data {base : Val} {a : Authority} {i : CallIndex} {s : Cpu}
    (entry : Entered base i s (entered i s)) (windows : DataWindows a s)
    (inputs : fieldInputs (operation i).kind (entered i s))
    (live : (performed i s).ms = none) :
    Crypto.X86_64.LocalReplay.DataGrants a (fieldCode (operation i).kind) (entered i s) := by
  let child := entered i s
  have lhs (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨false, child.regs.get .rdi + BitVec.ofNat 64 off, width⟩ := by
    rw [entry.left]
    exact windows.slotsRead _ _ _ fits
  have rhs (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨false, child.regs.get .rsi + BitVec.ofNat 64 off, width⟩ := by
    rw [entry.right]
    exact windows.slotsRead _ _ _ fits
  have readDest (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨false, child.regs.get .rcx + BitVec.ofNat 64 off, width⟩ := by
    rw [entry.output]
    exact windows.slotsRead _ _ _ fits
  have writeDest (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨true, child.regs.get .rcx + BitVec.ofNat 64 off, width⟩ := by
    rw [entry.output]
    have writable : ∀ j : CallIndex, (operation j).dst.val ≠ 9 := by decide +kernel
    exact windows.slotsWrite _ _ _ (writable i) fits
  have table (off width) (fits : off + width ≤ 40) :
      DataPermitted a ⟨false, child.regs.get .rdx + BitVec.ofNat 64 off, width⟩ := by
    rw [entry.modulus]
    exact windows.modulusRead _ _ fits
  have readLink : DataPermitted a ⟨false, child.regs.get .rsp, 8⟩ := by
    rw [entry.stack]
    exact windows.linkRead
  have leaf : Crypto.Ed25519.ScalarAdd.X86_64.Windows a child :=
    ⟨fun off fits => writeDest off 8 fits, fun off fits => readDest off 8 fits,
      fun off fits => lhs off 8 fits, fun off fits => rhs off 8 fits,
      fun off fits => table off 8 (by omega),
      fun off fits => by
        have zero : off = 0 := by omega
        subst off
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readLink⟩
  have scratchAddress : Crypto.HMACSHA256.X86_64.savedBase child = (callScratch s).base := by
    unfold Crypto.HMACSHA256.X86_64.savedBase callScratch
    rw [entry.stack, BitVec.sub_sub]
    rfl
  unfold performed at live
  cases shape : (operation i).kind with
  | add =>
    exact lift_leaf_grants (by decide +kernel)
      (Crypto.Ed25519.ScalarAdd.X86_64.data_grants leaf Crypto.Ed25519.ScalarAdd.X86_64.operands_checked (by simpa only [shape] using live))
  | sub =>
    exact lift_leaf_grants (by decide +kernel)
      (Crypto.Ed25519.ScalarAdd.X86_64.data_grants leaf (by decide +kernel) (by simpa only [shape] using live))
  | mul =>
    have ready : fieldInputs .mul child := by simpa only [shape] using inputs
    have rights : Crypto.P256.ModMul.X86_64.CallGrants a (reordered child) :=
      ⟨lhs, rhs, table, writeDest,
        fun off fits => by change DataPermitted a ⟨false, Crypto.HMACSHA256.X86_64.savedBase child + BitVec.ofNat 64 off, 8⟩; rw [scratchAddress]; exact windows.scratchRead _ fits,
        fun off fits => by change DataPermitted a ⟨true, Crypto.HMACSHA256.X86_64.savedBase child + BitVec.ofNat 64 off, 8⟩; rw [scratchAddress]; exact windows.scratchWrite _ fits, readLink⟩
    exact Crypto.Ed25519.ScalarMul.X86_64.reorderedGrants child a entry.live
      (mul_inputs (reordered child) ready.1 entry.live ready.2.2 ready.2.1) rights

end Crypto.Secp256k1.PointDouble.X86_64
