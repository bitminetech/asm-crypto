import Proofs.Ed25519PublicKey.ARM64CallerFieldAccess
import Proofs.Ed25519PublicKey.ARM64FieldArguments

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation FieldOperation DataArg)
open Crypto.Reference.SHA512Block (Word)

def pointLocalsStart : PointOperation → Nat
  | .addition => 64
  | .doubling => 256

def pointOutputStart : PointOperation → Nat
  | .addition => 864
  | .doubling => 736

def pointOffset (op : PointOperation) : DataArg → Nat
  | .stack offset => pointLocalsStart op + offset
  | .result offset => pointOutputStart op + offset

private theorem stackAddressExtend (root : Word) (start off : Nat) (small : off < 4096) :
    pointStackAddress root start + (BitVec.ofNat 12 off).zeroExtend 64 = pointStackAddress root (start + off) := by
  have extend : (BitVec.ofNat 12 off).zeroExtend 64 = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [extend]
  unfold pointStackAddress
  rw [BitVec.ofNat_add, BitVec.add_assoc]

private theorem interpretPointOffset {root : Word} {op : PointOperation} {s : Arm64.State}
    (arg : DataArg) (small : arg.offset < 4096)
    (sp : s.sp = pointStackAddress root (pointLocalsStart op))
    (out : s.readReg64 .x19 = pointStackAddress root (pointOutputStart op)) :
    fieldArgument arg s = pointStackAddress root (pointOffset op arg) := by
  cases arg with
  | stack off => exact (congrArg (· + (BitVec.ofNat 12 off).zeroExtend 64) sp).trans (stackAddressExtend root _ off small)
  | result off => exact (congrArg (· + (BitVec.ofNat 12 off).zeroExtend 64) out).trans (stackAddressExtend root _ off small)

private def rightOperandFits (op : PointOperation) (i : Nat) : Crypto.Ed25519.PublicKey.RISCV64.RightArg → Prop
  | .data arg => arg.offset < 4096 ∧ pointOffset op arg + 32 ≤ 1504
  | .twiceCoefficient =>
      match op with
      | .addition => callSite .addition i - 12 + 8 + 2728 = 3080
      | .doubling => False

private instance (op : PointOperation) (i : Nat) (arg : Crypto.Ed25519.PublicKey.RISCV64.RightArg) :
    Decidable (rightOperandFits op i arg) := by
  cases op <;> cases arg <;> unfold rightOperandFits <;> infer_instance

private theorem callOperandsFit (op : PointOperation) :
    ∀ i : Fin (pointCallList op).length,
      (callAt op i).destination.offset < 4096 ∧ pointOffset op (callAt op i).destination + 32 ≤ 1504 ∧
      (callAt op i).left.offset < 4096 ∧ pointOffset op (callAt op i).left + 32 ≤ 1504 ∧
      rightOperandFits op i.val (callAt op i).right := by
  cases op <;> decide +kernel

theorem callerFieldShape (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :
    fieldCalled op i s = linkedBranch (fieldCallSiteCpu op i s)
      (BitVec.ofNat 64 (fieldTarget op (callAt op i).operation) - BitVec.ofNat 64 (callSite op i.val)) := rfl

private theorem branchArgument (s : Arm64.State) (disp : Word) (j : Fin 3) :
    (linkedBranch s disp).readReg64 (callArgumentReg j) = s.readReg64 (callArgumentReg j) := by
  have covered : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide +kernel
  rcases covered j with rfl | rfl | rfl <;> rfl

private theorem branchStack (s : Arm64.State) (disp : Word) : (linkedBranch s disp).sp = s.sp := rfl


structure LinkedPointFieldContext (op : PointOperation) (root base : Word) (s : Arm64.State) : Prop where
  stack : s.sp = pointStackAddress root (pointLocalsStart op)
  output : s.readReg64 .x19 = pointStackAddress root (pointOutputStart op)
  aligned : s.spAligned = true
  rights : PointStackGrants root s
  coefficient : op = .addition → ∀ i : Fin 4, s.mem.canRead (base + 3080#64 + BitVec.ofNat 64 (i.val * 8)) 8 = true

structure PointFieldArguments (op : PointOperation) (i : Fin (pointCallList op).length)
    (s : Arm64.State) : Prop where
  memory : (fieldCalled op i s).mem = s.mem
  stack : (fieldCalled op i s).sp = s.sp
  dst : (fieldCalled op i s).readReg64 .x0 = fieldArgument (callAt op i).destination s
  left : (fieldCalled op i s).readReg64 .x1 = fieldArgument (callAt op i).left s
  right : (fieldCalled op i s).readReg64 .x2 = rightArgument (callAt op i) s

theorem fieldCall_arguments (op : PointOperation) (i : Fin (pointCallList op).length) (s : Arm64.State) :
    PointFieldArguments op i s := by
  let site := fieldCallSiteCpu op i s
  let disp := BitVec.ofNat 64 (fieldTarget op (callAt op i).operation) - BitVec.ofNat 64 (callSite op i.val)
  have prepare := pointArgs_effect (callAt op i) s
  have branch := linkedBranch_effect site disp
  constructor
  · rw [callerFieldShape]
    exact branch.memory.trans prepare.memory
  · rw [callerFieldShape]
    exact (branchStack site disp).trans prepare.stack
  · rw [callerFieldShape]
    exact (branchArgument site disp 0).trans prepare.destination
  · rw [callerFieldShape]
    exact (branchArgument site disp 1).trans prepare.left
  · rw [callerFieldShape]
    exact (branchArgument site disp 2).trans prepare.right

theorem pointFieldAccess_fromContext {op root base s} (i : Fin (pointCallList op).length)
    (ctx : LinkedPointFieldContext op root base s)
    (entry : s.pc = base + BitVec.ofNat 64 (callSite op i.val - 12)) :
    FieldAccess (callAt op i).operation (fieldCalled op i s) := by
  let f := fieldCalled op i s
  let call := callAt op i
  have args := fieldCall_arguments op i s
  have fits := callOperandsFit op i
  have wr : PointStackGrants root f := by
    intro off extent
    change (fieldCalled op i s).mem.canRead _ _ = true ∧ (fieldCalled op i s).mem.canWrite _ _ = true
    rw [args.memory]
    exact ctx.rights off extent
  have dst := args.dst.trans (interpretPointOffset call.destination fits.1 ctx.stack ctx.output)
  have src := args.left.trans (interpretPointOffset call.left fits.2.2.1 ctx.stack ctx.output)
  have rhs : ∀ j : Fin 4, f.mem.canRead (f.readReg64 .x2 + BitVec.ofNat 64 (j.val * 8)) 8 = true := by
    intro j
    change (fieldCalled op i s).mem.canRead ((fieldCalled op i s).readReg64 .x2 + _) _ = true
    rw [args.right]
    have loc := fits.2.2.2.2
    change rightOperandFits op i.val call.right at loc
    unfold rightArgument
    cases equal : call.right with
    | data arg =>
      rw [equal] at loc
      unfold rightOperandFits at loc
      change f.mem.canRead (fieldArgument arg s + BitVec.ofNat 64 (j.val * 8)) 8 = true
      rw [interpretPointOffset arg loc.1 ctx.stack ctx.output]
      exact pointField_readFromStack wr _ loc.2 j
    | twiceCoefficient =>
      change f.mem.canRead (s.pc + 8#64 + 2728#64 + BitVec.ofNat 64 (j.val * 8)) 8 = true
      rw [show f.mem = _ from args.memory]
      rw [equal] at loc
      have witness : op = .addition ∧ callSite op i.val - 12 + 8 + 2728 = 3080 := by
        cases op with
        | addition => exact ⟨rfl, loc⟩
        | doubling => exact False.elim loc
      have offset : BitVec.ofNat 64 (callSite op i.val - 12) + (8#64 + 2728#64) = 3080#64 := by
        rw [← show BitVec.ofNat 64 8 = 8#64 from rfl, ← show BitVec.ofNat 64 2728 = 2728#64 from rfl,
          ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← Nat.add_assoc, witness.2]
      have addr : s.pc + 8#64 + 2728#64 = base + 3080#64 := by
        rw [entry, BitVec.add_assoc (base + BitVec.ofNat 64 (callSite op i.val - 12)), BitVec.add_assoc base, offset]
      rw [addr]
      exact ctx.coefficient witness.1 j
  apply pointFieldAccess_fromStack wr (pointOffset op call.destination) (pointOffset op call.left)
    fits.2.1 fits.2.2.2.1 dst src rhs
  intro _
  refine ⟨pointLocalsStart op - 64, by cases op <;> decide, ?_, ?_⟩
  · have stack := args.stack.trans ctx.stack
    rwa [show pointLocalsStart op - 64 + 64 = pointLocalsStart op by cases op <;> decide]
  · unfold Arm64.State.spAligned
    rw [show f.sp = s.sp from args.stack]
    exact ctx.aligned

end Crypto.Ed25519.PublicKey.ARM64
