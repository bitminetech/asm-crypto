import Proofs.Secp256k1LiftX.X86FieldInputs

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.Baseline (Authority)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.P256.PointLoad.X86_64 (fieldRead mul_inputs)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

open Crypto.Secp256k1.PointAdd.X86_64 (fieldRun fieldCode fieldInputs)


theorem target_field (base : BitVec 64) (i : CallIndex) (op : FieldOp)
    (h : (plan i).op = .field op) :
    base + BitVec.ofNat 64 (targetOffset i) = fieldBase base op := by
  unfold targetOffset
  rw [h]
  cases op
  · exact (linked_multiplier base).symm
  · rfl
  · rfl

open Crypto.Secp256k1.ModPow.X86_64 (checked_access)
private theorem lift_leaf_grants {a : Authority} {s : Cpu} {ops : List Instr}
    (checked : ops.all (fun i => Crypto.Ed25519.ScalarAdd.X86_64.operationChecked i.op) = true)
    (data : Crypto.Ed25519.ScalarAdd.X86_64.DataGrants a ops s) : Crypto.X86_64.LocalReplay.DataGrants a ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at checked
    have kind := Crypto.Ed25519.ScalarAdd.X86_64.operation_checked checked.1
    obtain ⟨⟨events, seen, allowed⟩, tail⟩ := data
    exact ⟨⟨events, (Crypto.Secp256k1.PointAdd.X86_64.leaf_accesses s i kind).trans seen, allowed⟩, ih checked.2 tail⟩

theorem Invocation.field_grants {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u child : Cpu} {i : CallIndex}
    (regs : Registers base s u) (entry : EnteredCall i base u child) (addr : Addresses base s child i)
    (op : FieldOp) (inputs : fieldInputs op child) (live : (fieldRun op child).ms = none) :
    Crypto.X86_64.LocalReplay.DataGrants a (fieldCode op) child := by
  have lhs (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨false, child.regs.get .rdi + BitVec.ofNat 64 off, width⟩ := by
    rw [addr.left]
    have h := c.read_slot (plan i).left
    exact checked_access false h.extent h.read _ _ fits
  have rhs (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨false, child.regs.get .rsi + BitVec.ofNat 64 off, width⟩ := by
    rw [addr.right]
    have h := c.read_operand (plan i).right
    exact checked_access false h.extent h.read _ _ (by rw [c.storage_valid.width]; exact fits)
  have readDest (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨false, child.regs.get .rcx + BitVec.ofNat 64 off, width⟩ := by
    rw [addr.result]
    have h := c.read_slot (plan i).result
    exact checked_access false h.extent h.read _ _ fits
  have writeDest (off width) (fits : off + width ≤ 32) :
      DataPermitted a ⟨true, child.regs.get .rcx + BitVec.ofNat 64 off, width⟩ := by
    rw [addr.result]
    have h := c.write_slot (plan i).result
    exact checked_access true h.extent h.write _ _ fits
  have table (off width) (fits : off + width ≤ 40) :
      DataPermitted a ⟨false, child.regs.get .rdx + BitVec.ofNat 64 off, width⟩ := by
    rw [addr.table]
    exact checked_access false c.table.extent c.table.read _ _ (by change off + width ≤ 104; omega)
  have readLink : DataPermitted a ⟨false, child.regs.get .rsp, 8⟩ := by
    rw [link_address regs entry]
    have inside := regionSlice_inside (stackBuffer s) 208 8 c.stackRead.extent (by change 208 + 8 ≤ 464; decide)
    have valid : (returnSlot s).Valid :=
      regionSlice_valid _ _ _ c.stackRead.extent (by change 208 + 8 ≤ 464; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      checked_access false valid (a := a) (fun p h => c.stackRead.read p (inside p h)) 0 8 (by change 0 + 8 ≤ 8; decide)
  have leaf : Crypto.Ed25519.ScalarAdd.X86_64.Windows a child :=
    ⟨fun off fits => writeDest off 8 fits, fun off fits => readDest off 8 fits,
      fun off fits => lhs off 8 fits, fun off fits => rhs off 8 fits,
      fun off fits => table off 8 (by omega),
      fun off fits => by
        have zero : off = 0 := by omega
        subst off
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using readLink⟩
  have scratchAddress := scratch_address regs entry
  cases shape : op with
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
        fun off fits => by change DataPermitted a ⟨false, Crypto.HMACSHA256.X86_64.savedBase child + BitVec.ofNat 64 off, 8⟩; rw [scratchAddress]; exact checked_access false c.scratch_valid c.read_scratch.read _ _ fits,
        fun off fits => by change DataPermitted a ⟨true, Crypto.HMACSHA256.X86_64.savedBase child + BitVec.ofNat 64 off, 8⟩; rw [scratchAddress]; exact checked_access true c.scratch_valid c.write_scratch.write _ _ fits, readLink⟩
    exact Crypto.Ed25519.ScalarMul.X86_64.reorderedGrants child a entry.live
      (mul_inputs (reordered child) ready.1 entry.live ready.2.2 ready.2.1) rights

end Crypto.Secp256k1.LiftX.X86_64
