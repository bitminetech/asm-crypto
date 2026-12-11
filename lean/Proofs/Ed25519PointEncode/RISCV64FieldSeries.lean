import Proofs.Ed25519PointEncode.RISCV64FieldValue

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace CallerText observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt completeEvents)
open Crypto.Ed25519.PointEncode.ARM64 (slice disjointSlices)
open Crypto.Ed25519.PublicKey (setSignBit)

def bodyRegion (s : CPU) : Region := slice (stackRegion s) 0 368

theorem awaySlice {base : Addr} (c : Invocation base) (p : Addr)
    (away : ¬(bodyRegion c.cpu).Contains p) {off size : Nat} (fits : off + size ≤ 368) (pos : 0 < size) :
    ¬(slice (stackRegion c.cpu) off size).Contains p := by
  intro h
  apply away
  have toNat := Crypto.Ed25519.PointEncode.ARM64.slice_base c.stack.ram.noWrap
    (show off + size ≤ (stackRegion c.cpu).bytes from by change _ ≤ 480; omega) pos
  have zero := Crypto.Ed25519.PointEncode.ARM64.slice_base c.stack.ram.noWrap
    (show 0 + 368 ≤ (stackRegion c.cpu).bytes from by change 368 ≤ 480; decide) (by decide)
  unfold bodyRegion Region.Contains at *
  rw [toNat] at h
  rw [zero]
  change _ ≤ p.toNat ∧ p.toNat < _ + off + size at h
  change _ ≤ p.toNat ∧ p.toNat < _ + 368
  omega

private theorem awayFromRead {base : Addr} (c : Invocation base) (p : Addr)
    (held : readFootprint base c.cpu p) : ¬(bodyRegion c.cpu).Contains p :=
  fun h => c.stackShared p (Crypto.Ed25519.PointEncode.ARM64.slice_inside c.stack.ram.noWrap (by change 368 ≤ 480; decide) (by decide) p h) held

structure FieldOutcome {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  finish : FinishTail c s
  bytes : (setSignBit (encodeXLimb s) (encodeYLimb s)).bytes = (reference (pointAt c.cpu)).2
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = (powerEntry c.cpu).reg r
  kept : ∀ p, ¬(bodyRegion c.cpu).Contains p → s.mem.cells p = (powerEntry c.cpu).mem.cells p

structure ChildEvents {base : Addr} (c : Invocation base) (aligned : base.toNat % 8 = 0)
    (p x y fx : CPU) (pe xe ye fxe fye : List (List Access)) : Prop where
  power : pe = completeEvents (powerCaller c).clipped 255
  first : FieldTail c (multiplyStage true) p
  second : FieldTail c (multiplyStage false) x
  third : FieldTail c (freezeStage true) y
  fourth : FieldTail c (freezeStage false) fx
  multiplyX : ∃ t, Replay Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base)
    (execute (multiplyStage true).code p) Crypto.Ed25519.FeMul.RISCV64.program xe t
  multiplyY : ∃ t, Replay Crypto.Ed25519.FeMul.RISCV64.instructions (multiplyBase base)
    (execute (multiplyStage false).code x) Crypto.Ed25519.FeMul.RISCV64.program ye t
  freezeX : ∃ a b, Crypto.Ed25519.Freeze.RISCV64.Path (freezeBase base)
    (execute (freezeStage true).code y) a b ∧ fxe = a ++ b
  freezeY : ∃ a b, Crypto.Ed25519.Freeze.RISCV64.Path (freezeBase base)
    (execute (freezeStage false).code fx) a b ∧ fye = a ++ b

def fieldEvents (p x y fx : CPU) (pe xe ye fxe fye : List (List Access)) : List (List Access) :=
  ((((pe ++ (observePolyCode (multiplyStage true).code p ++ xe)) ++
    (observePolyCode (multiplyStage false).code x ++ ye)) ++
    (observePolyCode (freezeStage true).code y ++ fxe)) ++
    (observePolyCode (freezeStage false).code fx ++ fye))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem serialFields {base : Addr} (c : Invocation base) (a : base.toNat % 8 = 0) :
    ∃ out events, BorrowedSailTrace (borrow base c.cpu).protected (powerEntry c.cpu) events out ∧
      events.length ≤ Crypto.Ed25519.FePow.RISCV64.instructionBound + 2 * 236 + 2 * 56 + 16 ∧
      FieldOutcome c out ∧ ∃ p x y fx pe xe ye fxe fye,
        ChildEvents c a p x y fx pe xe ye fxe fye ∧ events = fieldEvents p x y fx pe xe ye fxe fye := by
  obtain ⟨p, powerEvents, child, powerSize, stack, pc, _, regs, platformPower, pow, frame, powerEq, _⟩ := serialPower c
  have power := widenTrace child (powerScope c)
  have powPerm := (c.permissions.preserved (power_path c).permissions).preserved power.permissions
  have powText := (powerText c c.text).native power
  have tx := powerReturnedTail c power stack pc regs
  obtain ⟨dxEvents, dx, dxSize, dxEq⟩ := (multiplyStage true).counted powText c.even tx.pc powPerm
  obtain ⟨x, xEvents, mulX, mulXSize, xResult, xResultEvents, ownsX⟩ := serialMultiply a true tx powText powPerm
  have xp := dx.append mulX
  have xPerm := powPerm.preserved xp.permissions
  have xText := powText.native xp
  have ty := tx.afterMultiply a true xp xResult
  obtain ⟨dyEvents, dy, dySize, dyEq⟩ := (multiplyStage false).counted xText c.even ty.pc xPerm
  obtain ⟨y, yEvents, mulY, mulYSize, yResult, yResultEvents, ownsY⟩ := serialMultiply a false ty xText xPerm
  have yp := dy.append mulY
  have yPerm := xPerm.preserved yp.permissions
  have yText := xText.native yp
  have tfx := ty.afterMultiply a false yp yResult
  obtain ⟨dfxEvents, dfx, dfxSize, dfxEq⟩ := (freezeStage true).counted yText c.even tfx.pc yPerm
  obtain ⟨fx, fxEvents, freezeX, freezeXSize, fxResult, fxResultEvents, ownsFX⟩ := serialFreeze a true tfx yText yPerm
  have fxp := dfx.append freezeX
  have fxPerm := yPerm.preserved fxp.permissions
  have fxText := yText.native fxp
  have tfy := tfx.afterFreezeX a fxp fxResult
  obtain ⟨dfyEvents, dfy, dfySize, dfyEq⟩ := (freezeStage false).counted fxText c.even tfy.pc fxPerm
  obtain ⟨fy, fyEvents, freezeY, freezeYSize, fyResult, fyResultEvents, ownsFY⟩ := serialFreeze a false tfy fxText fxPerm
  have fyp := dfy.append freezeY
  have finish := tfy.afterFreezeY a fyResult
  have kp (z : Addr) (away : ¬(bodyRegion c.cpu).Contains z) :=
    powerKeeps c p frame z (awaySlice c z away (off := 0) (size := 272) (by decide) (by decide))
      (awaySlice c z away (off := 272) (size := 32) (by decide) (by decide))
  have kx (z : Addr) (away : ¬(bodyRegion c.cpu).Contains z) :=
    multiplyKeeps true tx mulX ownsX z
      (awaySlice c z away (off := 208) (size := 64) (by decide) (by decide))
      (awaySlice c z away (off := 304) (size := 32) (by decide) (by decide))
  have ky (z : Addr) (away : ¬(bodyRegion c.cpu).Contains z) :=
    multiplyKeeps false ty mulY ownsY z
      (awaySlice c z away (off := 208) (size := 64) (by decide) (by decide))
      (awaySlice c z away (off := 336) (size := 32) (by decide) (by decide))
  have kfx (z : Addr) (away : ¬(bodyRegion c.cpu).Contains z) :=
    freezeKeeps true tfx freezeX ownsFX z (awaySlice c z away (off := 272) (size := 32) (by decide) (by decide))
  have kfy (z : Addr) (away : ¬(bodyRegion c.cpu).Contains z) :=
    freezeKeeps false tfy freezeY ownsFY z (awaySlice c z away (off := 304) (size := 32) (by decide) (by decide))
  have kinput (z : Addr) (h : (inputRegion c.cpu).Contains z) : p.mem.cells z = c.cpu.mem.cells z := by
    have r : readFootprint base c.cpu z := .inr (.inr (.inr (.inr (.inr h))))
    exact (kp z (awayFromRead c z r)).trans (powerOutside c z (fun h => c.stackShared z h r) r)
  have kinputX (z : Addr) (h : (inputRegion c.cpu).Contains z) : x.mem.cells z = c.cpu.mem.cells z := by
    have r : readFootprint base c.cpu z := .inr (.inr (.inr (.inr (.inr h))))
    exact (kx z (awayFromRead c z r)).trans (kinput z h)
  have apart (lo low hi high : Nat) (lowFit : lo + low ≤ 480) (highFit : hi + high ≤ 480)
      (pl : 0 < low) (ph : 0 < high) (sep : lo + low ≤ hi) :=
    disjointSlices (lo := lo) (lowCount := low) (hi := hi) (highCount := high)
      c.stack.ram.noWrap lowFit highFit pl ph sep
  have inverse : fieldAt x (localAddr c.cpu 272) = fieldAt p (localAddr c.cpu 272) := by
    apply localField c (s := x) (t := p) (off := 272) (by decide)
    intro z hit
    exact multiplyKeeps true tx mulX ownsX z
      (fun h => apart 208 64 272 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 272 32 304 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨hit, h⟩)
  have looseX : fieldAt y (localAddr c.cpu 304) = fieldAt x (localAddr c.cpu 304) := by
    apply localField c (s := y) (t := x) (off := 304) (by decide)
    intro z hit
    exact multiplyKeeps false ty mulY ownsY z
      (fun h => apart 208 64 304 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
      (fun h => apart 304 32 336 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨hit, h⟩)
  have looseY : fieldAt fx (localAddr c.cpu 336) = fieldAt y (localAddr c.cpu 336) := by
    apply localField c (s := fx) (t := y) (off := 336) (by decide)
    intro z hit
    exact freezeKeeps true tfx freezeX ownsFX z
      (fun h => apart 272 32 336 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨h, hit⟩)
  have fixedX : fieldAt fy (localAddr c.cpu 272) = fieldAt fx (localAddr c.cpu 272) := by
    apply localField c (s := fy) (t := fx) (off := 272) (by decide)
    intro z hit
    exact freezeKeeps false tfy freezeY ownsFY z
      (fun h => apart 272 32 304 32 (by decide) (by decide) (by decide) (by decide) (by decide) z ⟨hit, h⟩)
  have coordX : fieldAt p (slice (inputRegion c.cpu) 0 32).base = coordinate (pointAt c.cpu) 0 :=
    (inputField c (s := p) (t := c.cpu) (off := 0) (by decide) kinput).trans (coordinateAt c.cpu 0).symm
  have coordY : fieldAt x (slice (inputRegion c.cpu) 32 32).base = coordinate (pointAt c.cpu) 1 :=
    (inputField c (s := x) (t := c.cpu) (off := 32) (by decide) kinputX).trans (coordinateAt c.cpu 1).symm
  have powValue := powerValueInLocals c p pow
  have xValue := multiplyValue true a tx xResult
  have yValue := multiplyValue false a ty yResult
  have fxValue := freezeValue true a tfx fxResult
  have fyValue := freezeValue false a tfy fyResult
  rw [show pointOffset true = 0 from rfl, coordX] at xValue
  rw [show pointOffset false = 32 from rfl, coordY, inverse] at yValue
  rw [show looseOffset true = 304 from rfl, looseX] at fxValue
  rw [show looseOffset false = 336 from rfl, looseY] at fyValue
  have encX : (encodeXLimb fy).bytes = fieldAt fy (localAddr c.cpu 272) := by
    have ptr : fy.reg 2#5 = localAddr c.cpu 272 := by
      rw [finish.stack]
      change c.cpu.reg 2#5 - 208#64 = c.cpu.reg 2#5 - 480#64 + 272#64
      bv_omega
    unfold encodeXLimb fieldAt
    rw [ptr]
  have encY : (encodeYLimb fy).bytes = fieldAt fy (localAddr c.cpu 304) := by
    have ptr : fy.reg 2#5 + 32#64 = localAddr c.cpu 304 := by
      rw [finish.stack]
      change c.cpu.reg 2#5 - 208#64 + 32#64 = c.cpu.reg 2#5 - 480#64 + 304#64
      bv_omega
    unfold encodeYLimb fieldAt
    rw [ptr]
  rw [fixedX] at encX
  have packed := field_results (p := pointAt c.cpu) powValue xValue yValue (encX.trans fxValue) (encY.trans fyValue)
  have platform (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
      fy.reg r = (powerEntry c.cpu).reg r := by
    have wrapper (stage : FieldStage) (u : CPU) :
        (execute stage.code u).reg r = u.reg r := by
      apply execute_keeps_register
      rcases held with rfl | rfl <;> cases stage <;> decide +kernel
    have mulOK : r ∉ Crypto.Ed25519.FeMul.RISCV64.localClobbers := by
      rcases held with rfl | rfl <;> decide +kernel
    have freezeOK : r ∉ Crypto.Ed25519.Freeze.RISCV64.localClobbers := by
      rcases held with rfl | rfl <;> decide +kernel
    exact (fyResult.saved r freezeOK).trans ((wrapper _ _).trans
      ((fxResult.saved r freezeOK).trans ((wrapper _ _).trans
        ((yResult.saved r mulOK).trans ((wrapper _ _).trans
          ((xResult.saved r mulOK).trans ((wrapper _ _).trans (platformPower r held))))))))
  refine ⟨fy, _, ((((power.append xp).append yp).append fxp).append fyp),
    by simp only [List.length_append]; omega,
    ⟨finish, packed, platform, fun z away =>
      (kfy z away).trans ((kfx z away).trans ((ky z away).trans ((kx z away).trans (kp z away))))⟩,
    ⟨p, x, y, fx, powerEvents, xEvents, yEvents, fxEvents, fyEvents,
      ⟨powerEq, tx, ty, tfx, tfy, ⟨x, xResultEvents⟩, ⟨y, yResultEvents⟩, fxResultEvents, fyResultEvents⟩, ?_⟩⟩
  simp only [fieldEvents, dxEq, dyEq, dfxEq, dfyEq]

end Crypto.Ed25519.PointEncode.RISCV64
