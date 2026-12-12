import Proofs.Ed25519Sign.ARM64RootMemory

namespace Crypto.Ed25519.Sign.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Reference.SHA512Block (Word)
open Crypto.Ed25519.ScalarReduce.ARM64 (blockAt)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Poly1305.ARM64 (NativeABIFields)

def afterProduct : Scalar.Product → Nat
  | .challenge => stageStart .unscale
  | .unscale => stageStart .scalarAdd

def productPosition : Scalar.Product → Nat
  | .challenge => 320
  | .unscale => 128

def productWrites (kind : Scalar.Product) (root : Word) : Region :=
  Crypto.HMACSHA256.regionSlice (localFrame root) (1216 + productPosition kind) 32

private theorem productCursor {profile base scope initial s out kind}
    (c : RootInput profile base scope initial)
    (q : RootCursor base scope initial s (stageStart (Scalar.Product.slot kind).stage))
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (path : Schedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩)
    {a : Crypto.Ed25519.ScalarMul.ARM64.Standard.Invocation (Scalar.mulBase base)}
    (view : CPUProjection a.cpu = CPUProjection (childEntry kind.slot.stage s))
    (result : Crypto.Ed25519.ScalarMul.ARM64.Standard.Result a out)
    (pc : out.pc = base + BitVec.ofNat 64 (stageSite kind.slot.stage + 4))
    (frame : ∀ p, scope.protected p →
      ¬(Scalar.resultArea kind.slot initial.sp (initial.readReg64 .x2)).Contains p →
      out.mem.cells p = s.mem.cells p) :
    RootCursor base scope initial out (afterProduct kind) ∧ out.sp = s.sp ∧ NativeABIFields s out := by
  have args := Scalar.setup kind.slot base (initial.readReg64 .x2) s a.cpu q.pc
    q.args.modulus q.args.signature view
  have stack := result.abi.stack.trans args.2.1
  have save := SavedArgs.through (by cases kind <;> decide : kind.slot.stage ≠ .expand) q.args view result.abi
  have nextPC : out.pc = base + BitVec.ofNat 64 (afterProduct kind) := by cases kind <;> exact pc
  refine ⟨q.advance c nextPC result.status stack save
    (path.keepsStack initial.sp (fun p h => .inr (c.owned.stack p h)) q.stack) ?_,
    stack, platformThrough view result.abi⟩
  intro p owned outside
  apply frame p owned
  intro h
  apply outside
  exact workContains q.stack.space (1216 + productPosition kind) 32
    (by cases kind <;> decide) (by cases kind <;> exact h)

structure ProductResult {base : Word} {scope : BorrowScope} {initial s out : State}
    (kind : Scalar.Product) : Prop where
  cursor : RootCursor base scope initial out (afterProduct kind)
  stack : out.sp = s.sp
  platform : NativeABIFields s out
  value : blockAt out.mem (out.sp + BitVec.ofNat 64 (productPosition kind)) =
    Crypto.Ed25519.ScalarMul.rfcMontgomery
      (blockAt s.mem (s.sp + BitVec.ofNat 64 kind.slot.leftOffset))
      (blockAt s.mem (kind.slot.rightAddress base s.sp))
  frame : ∀ p, scope.protected p → ¬(productWrites kind initial.sp).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem productResult {profile base scope initial s out kind}
    (c : RootInput profile base scope initial)
    (q : RootCursor base scope initial s (stageStart (Scalar.Product.slot kind).stage))
    {env : BorrowEnvironment scope (fun _ => True)} {tick events fpcr}
    (path : Schedule env tick ⟨s, fpcr⟩ events ⟨out, fpcr⟩)
    {a : Crypto.Ed25519.ScalarMul.ARM64.Standard.Invocation (Scalar.mulBase base)}
    (view : CPUProjection a.cpu = CPUProjection (childEntry kind.slot.stage s))
    (held : SameCellsOn scope.protected s.mem a.cpu.mem)
    (result : Crypto.Ed25519.ScalarMul.ARM64.Standard.Result a out)
    (pc : out.pc = base + BitVec.ofNat 64 (stageSite kind.slot.stage + 4))
    (frame : ∀ p, scope.protected p →
      ¬(Scalar.resultArea kind.slot initial.sp (initial.readReg64 .x2)).Contains p →
      out.mem.cells p = s.mem.cells p) :
    ProductResult (base := base) (scope := scope) (initial := initial) (s := s) (out := out) kind := by
  obtain ⟨cursor, stack, platform⟩ := productCursor c q path view result pc frame
  have value := Scalar.Product.value (RootCursor.scalarInput c q) result view held
  refine ⟨cursor, stack, platform, ?_, ?_⟩
  · rw [stack]
    cases kind <;> exact value
  · cases kind <;> exact frame

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
theorem product_pair {profile base kind scopeL scopeR initialL initialR s t}
    (left : RootInput profile base scopeL initialL) (right : RootInput profile base scopeR initialR)
    (qL : RootCursor base scopeL initialL s (stageStart (Scalar.Product.slot kind).stage))
    (qR : RootCursor base scopeR initialR t (stageStart (Scalar.Product.slot kind).stage))
    (stack : s.sp = t.sp) (signature : initialL.readReg64 .x2 = initialR.readReg64 .x2)
    (leftBound : kind = .challenge → (readLimbs s.mem (s.sp + 288#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (rightBound : kind = .challenge → (readLimbs t.mem (t.sp + 288#64)).value < Crypto.Ed25519.ScalarAdd.order)
    (envL : BorrowEnvironment scopeL (fun _ => True)) (envR : BorrowEnvironment scopeR (fun _ => True))
    (tick : Nat) :
    ∃ outL outR events,
      (∀ fpcr, Schedule envL tick ⟨s, fpcr⟩ events ⟨outL, fpcr⟩) ∧
      (∀ fpcr, Schedule envR tick ⟨t, fpcr⟩ events ⟨outR, fpcr⟩) ∧
      events.length ≤ (stageSetup kind.slot.stage).length + 225 ∧
      ProductResult (base := base) (scope := scopeL) (initial := initialL) (s := s) (out := outL) kind ∧
      ProductResult (base := base) (scope := scopeR) (initial := initialR) (s := t) (out := outR) kind := by
  obtain ⟨outL, outR, events, a, b, runL, runR, work, pcL, pcR, mulL, mulR, viewL, viewR,
    cellsL, cellsR, frameL, frameR⟩ :=
    Scalar.Product.stage_pair (RootCursor.scalarInput left qL) (RootCursor.scalarInput right qR)
      stack signature leftBound rightBound envL envR tick
  exact ⟨outL, outR, events, runL, runR, work, productResult left qL (runL 0) viewL cellsL mulL pcL frameL,
    productResult right qR (runR 0) viewR cellsR mulR pcR frameR⟩

#print axioms product_pair

end Crypto.Ed25519.Sign.ARM64
