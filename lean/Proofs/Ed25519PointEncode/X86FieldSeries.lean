import Proofs.Ed25519PointEncode.X86FieldValue

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.SHA512Block.X86_64 (blockObservation seedCall seedCallAccess)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Ed25519.FePow.X86_64 (fieldAt)
open Crypto.Ed25519.PointEncode.ARM64 (slice disjointSlices)
open Crypto.Ed25519.PublicKey (setSignBit)

def bodyRegion (s : Cpu) : Region := slice (stackRegion s) 0 336

private theorem awaySlice {base : Val} (c : Invocation base) (p : Val)
    (away : ¬(bodyRegion c.cpu).Contains p) {off size : Nat} (fits : off + size ≤ 336) (pos : 0 < size) :
    ¬(slice (stackRegion c.cpu) off size).Contains p := by
  intro h
  apply away
  have toNat := Crypto.Ed25519.PointEncode.ARM64.slice_base c.stackValid
    (show off + size ≤ (stackRegion c.cpu).bytes from by change _ ≤ 392; omega) pos
  have zero := Crypto.Ed25519.PointEncode.ARM64.slice_base c.stackValid
    (show 0 + 336 ≤ (stackRegion c.cpu).bytes from by change 336 ≤ 392; decide) (by decide)
  unfold bodyRegion Region.Contains at *
  rw [toNat] at h
  rw [zero]
  change _ ≤ p.toNat ∧ p.toNat < _ + off + size at h
  change _ ≤ p.toNat ∧ p.toNat < _ + 336
  omega

private theorem awayFromRead {base : Val} (c : Invocation base) (p : Val)
    (held : readFootprint base c.cpu p) : ¬(bodyRegion c.cpu).Contains p :=
  fun h => c.stackShared p (stackSliceInside c (by decide) (by decide) p h) held

structure FieldOutcome {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  finish : FinishTail c s
  bytes : (setSignBit (encodeXLimb s) (encodeYLimb s)).bytes = (reference (pointAt c.cpu)).2
  kept : ∀ p, ¬(bodyRegion c.cpu).Contains p → s.mem.read p = (powerEntry c.cpu).mem.read p

structure ChildEvents {base : Val} (c : Invocation base)
    (p x y fx : Cpu) (xe ye fxe fye : List Event) : Prop where
  first : FieldTail c (multiplyStage true) p
  second : FieldTail c (multiplyStage false) x
  third : FieldTail c (freezeStage true) y
  fourth : FieldTail c (freezeStage false) fx
  multiplyX : xe = publicEvents Crypto.Ed25519.FeMul.X86_64.program ((multiplyStage true).called p)
  multiplyY : ye = publicEvents Crypto.Ed25519.FeMul.X86_64.program ((multiplyStage false).called x)
  freezeX : ∃ a b, Crypto.Ed25519.Freeze.X86_64.Path (base := freezeBase base) (authority := c.auth)
    ((freezeStage true).called y) a b ∧ fxe = a ++ b
  freezeY : ∃ a b, Crypto.Ed25519.Freeze.X86_64.Path (base := freezeBase base) (authority := c.auth)
    ((freezeStage false).called fx) a b ∧ fye = a ++ b

def dispatchEvents (stage : FieldStage) (s : Cpu) : List Event :=
  blockObservation stage.arguments s ++
    [((run stage.arguments s).rip, seedCall stage.displacement, seedCallAccess (run stage.arguments s))]

def fieldEvents (p x y fx : Cpu) (pe xe ye fxe fye : List Event) : List Event :=
  ((((((((pe ++ dispatchEvents (multiplyStage true) p) ++ xe) ++ dispatchEvents (multiplyStage false) x) ++
    ye) ++ dispatchEvents (freezeStage true) y) ++ fxe) ++ dispatchEvents (freezeStage false) fx) ++ fye)

attribute [local irreducible] powerEntry multiplyCaller freezeCaller FieldStage.called

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem serialFields {base : Val} (c : Invocation base) (a : PowerAlignment c) {p : Cpu}
    {powerEvents : List Event} (recip : PowerStage c a p powerEvents) :
    ∃ out events, NativePath base c.auth (powerEntry c.cpu) events out ∧
      events.length ≤ Crypto.Ed25519.FePow.X86_64.instructionBound + 2 * 157 + 2 * 39 + 16 ∧
      FieldOutcome c out ∧ ∃ x y fx xe ye fxe fye,
        ChildEvents c p x y fx xe ye fxe fye ∧ events = fieldEvents p x y fx powerEvents xe ye fxe fye := by
  obtain ⟨power, powerSize, pow, ownsPower⟩ := recip
  have tx := powerReturnedTail c a power pow
  obtain ⟨x, xEvents, mulX, mulXSize, xResult, xResultEvents, ownsX⟩ := serialMultiply a true tx
  obtain ⟨dX, dx, dxSize, dxEq⟩ := tx.nativeDispatch
  have ty := tx.afterMultiply a true (NativePath.append dx mulX) xResult
  obtain ⟨y, yEvents, mulY, mulYSize, yResult, yResultEvents, ownsY⟩ := serialMultiply a false ty
  obtain ⟨dY, dy, dySize, dyEq⟩ := ty.nativeDispatch
  have tfx := ty.afterMultiply a false (NativePath.append dy mulY) yResult
  obtain ⟨fx, fxEvents, freezeX, freezeXSize, fxResult, fxResultEvents, ownsFX⟩ := serialFreeze a true tfx
  obtain ⟨dFX, dfx, dfxSize, dfxEq⟩ := tfx.nativeDispatch
  have tfy := tfx.afterFreezeX a (NativePath.append dfx freezeX) fxResult
  obtain ⟨fy, fyEvents, freezeY, freezeYSize, fyResult, fyResultEvents, ownsFY⟩ := serialFreeze a false tfy
  obtain ⟨dFY, dfy, dfySize, dfyEq⟩ := tfy.nativeDispatch
  have finish := tfy.afterFreezeY a (NativePath.append dfy freezeY) fyResult
  have kp (z : Val) (away : ¬(bodyRegion c.cpu).Contains z) :=
    powerKeeps c power ownsPower z (awaySlice c z away (off := 0) (size := 232) (by decide) (by decide)) (awaySlice c z away (off := 240) (size := 32) (by decide) (by decide))
  have kx (z : Val) (away : ¬(bodyRegion c.cpu).Contains z) :=
    multiplyKeeps true tx mulX ownsX z (awaySlice c z away (off := 232) (size := 8) (by decide) (by decide))
      (awaySlice c z away (off := 160) (size := 72) (by decide) (by decide)) (awaySlice c z away (off := 272) (size := 32) (by decide) (by decide))
  have ky (z : Val) (away : ¬(bodyRegion c.cpu).Contains z) :=
    multiplyKeeps false ty mulY ownsY z (awaySlice c z away (off := 232) (size := 8) (by decide) (by decide))
      (awaySlice c z away (off := 160) (size := 72) (by decide) (by decide)) (awaySlice c z away (off := 304) (size := 32) (by decide) (by decide))
  have kfx (z : Val) (away : ¬(bodyRegion c.cpu).Contains z) :=
    freezeKeeps true tfx freezeX ownsFX z (awaySlice c z away (off := 232) (size := 8) (by decide) (by decide))
      (awaySlice c z away (off := 240) (size := 32) (by decide) (by decide))
  have kfy (z : Val) (away : ¬(bodyRegion c.cpu).Contains z) :=
    freezeKeeps false tfy freezeY ownsFY z (awaySlice c z away (off := 232) (size := 8) (by decide) (by decide))
      (awaySlice c z away (off := 272) (size := 32) (by decide) (by decide))
  have kinput (z : Val) (h : (inputRegion c.cpu).Contains z) : p.mem.read z = c.cpu.mem.read z := by
    have r : readFootprint base c.cpu z := .inr (.inr (.inr (.inr (.inr (.inr h)))))
    exact (kp z (awayFromRead c z r)).trans (powerEntryOutside c z (fun h => c.stackShared z h r))
  have kinputX (z : Val) (h : (inputRegion c.cpu).Contains z) : x.mem.read z = c.cpu.mem.read z := by
    have r : readFootprint base c.cpu z := .inr (.inr (.inr (.inr (.inr (.inr h)))))
    exact (kx z (awayFromRead c z r)).trans (kinput z h)
  have apart (lo low hi high : Nat) (lowFit : lo + low ≤ 392) (highFit : hi + high ≤ 392)
      (pl : 0 < low) (ph : 0 < high) (sep : lo + low ≤ hi) :=
    disjointSlices (lo := lo) (lowCount := low) (hi := hi) (highCount := high)
      c.stackValid lowFit highFit pl ph sep
  have inverse : fieldAt x (localAddr c.cpu 240) = fieldAt p (localAddr c.cpu 240) := by
    apply localField c (s := x) (t := p) (off := 240) (by decide)
    intro z hit
    exact multiplyKeeps true tx mulX ownsX z
      (fun h => apart 232 8 240 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 160 72 240 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 240 32 272 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨hit, h⟩)
  have looseX : fieldAt y (localAddr c.cpu 272) = fieldAt x (localAddr c.cpu 272) := by
    apply localField c (s := y) (t := x) (off := 272) (by decide)
    intro z hit
    exact multiplyKeeps false ty mulY ownsY z
      (fun h => apart 232 8 272 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 160 72 272 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 272 32 304 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨hit, h⟩)
  have looseY : fieldAt fx (localAddr c.cpu 304) = fieldAt y (localAddr c.cpu 304) := by
    apply localField c (s := fx) (t := y) (off := 304) (by decide)
    intro z hit
    exact freezeKeeps true tfx freezeX ownsFX z
      (fun h => apart 232 8 304 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 240 32 304 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
  have fixedX : fieldAt fy (localAddr c.cpu 240) = fieldAt fx (localAddr c.cpu 240) := by
    apply localField c (s := fy) (t := fx) (off := 240) (by decide)
    intro z hit
    exact freezeKeeps false tfy freezeY ownsFY z
      (fun h => apart 232 8 240 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 240 32 272 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨hit, h⟩)
  have coordX : fieldAt p (slice (inputRegion c.cpu) 0 32).base = coordinate (pointAt c.cpu) 0 :=
    (inputField c (s := p) (t := c.cpu) (off := 0) (by decide) kinput).trans (coordinateAt c.cpu 0).symm
  have coordY : fieldAt x (slice (inputRegion c.cpu) 32 32).base = coordinate (pointAt c.cpu) 1 :=
    (inputField c (s := x) (t := c.cpu) (off := 32) (by decide) kinputX).trans (coordinateAt c.cpu 1).symm
  have powValue := powerValueInLocals c a p pow
  have xValue := multiplyValue true a tx xResult
  have yValue := multiplyValue false a ty yResult
  have fxValue := freezeValue true a tfx fxResult
  have fyValue := freezeValue false a tfy fyResult
  rw [show pointOffset true = 0 from rfl, coordX] at xValue
  rw [show pointOffset false = 32 from rfl, coordY, inverse] at yValue
  rw [show looseOffset true = 272 from rfl, looseX] at fxValue
  rw [show looseOffset false = 304 from rfl, looseY] at fyValue
  have encX : (encodeXLimb fy).bytes = fieldAt fy (localAddr c.cpu 240) := by
    have ptr : fy.regs.get .rsp = localAddr c.cpu 240 := by
      rw [finish.stack]
      change c.cpu.regs.get .rsp - 152#64 = c.cpu.regs.get .rsp - 392#64 + 240#64
      bv_omega
    unfold encodeXLimb fieldAt
    rw [ptr]
  have encY : (encodeYLimb fy).bytes = fieldAt fy (localAddr c.cpu 272) := by
    have ptr : fy.regs.get .rsp + 32#64 = localAddr c.cpu 272 := by
      rw [finish.stack]
      change c.cpu.regs.get .rsp - 152#64 + 32#64 = c.cpu.regs.get .rsp - 392#64 + 272#64
      bv_omega
    unfold encodeYLimb fieldAt
    rw [ptr]
  rw [fixedX] at encX
  have packed := field_results (p := pointAt c.cpu) powValue xValue yValue (encX.trans fxValue) (encY.trans fyValue)
  refine ⟨fy, _, ((((((((power.append dx).append mulX).append dy).append mulY).append dfx).append freezeX).append dfy).append freezeY),
    by simp only [List.length_append]; omega,
    ⟨finish, packed, fun z away =>
      (kfy z away).trans ((kfx z away).trans ((ky z away).trans ((kx z away).trans (kp z away))))⟩,
    ⟨x, y, fx, xEvents, yEvents, fxEvents, fyEvents,
      ⟨tx, ty, tfx, tfy, xResultEvents, yResultEvents, fxResultEvents, fyResultEvents⟩, ?_⟩⟩
  simp only [fieldEvents, dispatchEvents, dxEq, dyEq, dfxEq, dfyEq, List.append_assoc, afterMultiply, multiplyStage, freezeStage, Bool.false_eq_true, if_false, if_true]

end Crypto.Ed25519.PointEncode.X86_64
