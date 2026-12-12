import Proofs.Ed25519PointDecode.RISCV64MultiplyT

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (execute dataEvents callerLeave)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode_length)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open PointEncode (Encoding)

def writeParts : List Part := [.control .output, .field multiplyTStage]
def successParts : List Part := writeParts ++ [.control .success, .control .leave]

structure CoordinatesWritten (base : Addr) (root : BorrowScope) (s out : CPU) (x y : Encoding)
    (events : List (List Access)) (original : CPU) : Prop where
  sail : BorrowedSailTrace root.protected s events out
  observed : PublicTrace base original writeParts events
  count : events.length ≤ fieldStageBound + 64
  pc : out.pc = base + 552#64
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 8#5 = s.reg 8#5
  abscissa : fieldAt out (s.reg 8#5) = x
  ordinate : fieldAt out (s.reg 8#5 + 32#64) = y
  projectiveOne : fieldAt out (s.reg 8#5 + 64#64) = PointDecode.one
  product : fieldAt out (s.reg 8#5 + 96#64) = mul x y
  frame : ∀ p, ¬(resultArea s).Contains p → ¬(powerScratch s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 16000 in
theorem writePointSail {base : Addr} {root : BorrowScope} {s original : CPU} {x y : Encoding}
    (ctx : PrefixContext base root s) (place : OutputPlacement base s) (pc : s.pc = base + 474#64)
    (abscissa : fieldAt s (localField s 96).base = x) (ordinate : fieldAt s (localField s 0).base = y)
    (data : ∀ a ∈ dataEvents outputCoordinates s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (stack : s.reg 2#5 = localStack original) (output : s.reg 8#5 = original.reg 11#5) :
    ∃ out events, CoordinatesWritten base root s out x y events original := by
  let copied := execute outputCoordinates s
  have even : base.toNat % 2 = 0 := by have := ctx.placement.baseAligned; omega
  have path := outputCoordinatesSail ctx.wrapper pc (evenSite even (by decide) pc) ctx.rights data
  obtain ⟨copyPC, copySP, copyDest, _, _⟩ := outputCoordinates_effect s
  change copied.reg 2#5 = s.reg 2#5 at copySP
  change copied.reg 8#5 = s.reg 8#5 at copyDest
  have mulSite : copied.pc = base + 540#64 := by
    change copied.pc = _ at copyPC
    rw [copyPC, pc, BitVec.add_assoc]
    rfl
  have copying := outputValues ctx.placement.stack place.valid place.stack
  have filled := ctx.follow path copySP
  have place2 := place.follow path copySP copyDest
  have localOperand (off : Nat) (fit : off + 32 ≤ 352) :
      fieldAt copied (localField copied off).base = fieldAt s (localField s off).base := by
    have same : (localField copied off).base = (localField s off).base := by
      simp only [localField, copySP]
    rw [same]
    apply heldField (localField_valid s ctx.placement.stack off fit) rfl
    intro p h
    exact outputMemoryKeeps ctx.placement.stack place.valid place.stack p
      (fun hit => place.stack p ⟨localField_inside s ctx.placement.stack off fit p h, hit⟩)
  obtain ⟨out, mulEvents, multiplied, count, exit, sp, result, _, product, keeps, observed⟩ :=
    multiplyTSail filled place2 mulSite ((localOperand 96 (by decide)).trans abscissa)
      ((localOperand 0 (by decide)).trans ordinate)
  have productArea : tArea copied = tArea s := by
    simp only [tArea, resultArea, copyDest]
  have nestedArea : powerScratch copied = powerScratch s := by
    simp only [powerScratch, copySP]
  have coordinate (off : Nat) (fit : off + 32 ≤ 96) :
      fieldAt out (s.reg 8#5 + BitVec.ofNat 64 off) = fieldAt copied (s.reg 8#5 + BitVec.ofNat 64 off) := by
    have region : (slice (resultArea s) off 32).Valid :=
      slice_valid place.valid (Nat.le_trans fit (by decide : 96 ≤ 128)) (by decide)
    have sep : (slice (resultArea s) off 32).Disjoint (tArea s) :=
      disjointSlices (lo := off) (hi := 96) (lowCount := 32) (highCount := 32) place.valid
        (Nat.le_trans fit (by decide : 96 ≤ 128)) (by change 96 + 32 ≤ 128; decide) (by decide) (by decide) fit
    apply heldField region rfl
    intro p hit
    apply keeps p
    · rw [productArea]
      exact fun t => sep p ⟨hit, t⟩
    · rw [nestedArea]
      exact fun scratch => place.scratch p ⟨scratch,
        slice_inside place.valid (Nat.le_trans fit (by decide : 96 ≤ 128)) (by decide) p hit⟩
  have zeroOffset : fieldAt out (s.reg 8#5) = fieldAt copied (s.reg 8#5) := by
    simpa only [BitVec.add_zero] using coordinate 0 (by decide)
  have copyTrace := PublicTrace.single (PublicPart.control (f := .output) pc stack (fun impossible => nomatch impossible)
    (fun _ => output))
  have mulTrace : PublicTrace base original [.field multiplyTStage] mulEvents :=
    .single (.field observed (copySP.trans stack) (fun _ => copyDest.trans output)
      (fun impossible => nomatch impossible) (fun impossible => nomatch impossible))
  refine ⟨out, _, path.append multiplied, copyTrace.append mulTrace, ?_, exit, sp.trans copySP, result.trans copyDest,
    zeroOffset.trans (copying.1.trans abscissa),
    (coordinate 32 (by decide)).trans (copying.2.1.trans ordinate),
    (coordinate 64 (by decide)).trans copying.2.2, ?_, ?_⟩
  · simp only [List.length_append, observePolyCode_length]
    have copyCount : outputCoordinates.length ≤ 64 := by decide +kernel
    omega
  · rw [productArea] at product
    exact product
  · intro p outside scratch
    have target : ¬(tArea copied).Contains p := fun hit => outside (tArea_inside place.valid p (productArea ▸ hit))
    exact (keeps p target (nestedArea.symm ▸ scratch)).trans
      (outputMemoryKeeps ctx.placement.stack place.valid place.stack p outside)


open Crypto.RISCV64 (MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees OpSchedule SystemRegistersAgree)
open Crypto.Ed25519.PublicKey.RISCV64 (NativeOp nativeInstruction)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.X25519.Add (fieldRegion)

structure SuccessfulPoint (original returned : CPU) (pointer : Addr) (x y : Encoding) : Prop where
  pc : returned.pc = original.reg 1#5 &&& ~~~(1#64)
  status : returned.reg 10#5 = 0#64
  sp : returned.reg 2#5 = original.reg 2#5
  saved : ∀ i : Fin 13, returned.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    original.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  abscissa : fieldAt returned pointer = x
  ordinate : fieldAt returned (pointer + 32#64) = y
  projectiveOne : fieldAt returned (pointer + 64#64) = PointDecode.one
  product : fieldAt returned (pointer + 96#64) = mul x y

set_option maxRecDepth 16000 in
theorem successWithSavedFrame {base : Addr} {root : BorrowScope} {original start written : CPU}
    {x y : Encoding} {front events : List (List Access)}
    (reaches : BorrowedSailTrace root.protected original front start)
    (count : front.length ≤ 22 * fieldStageBound + 225)
    (ctx : PrefixContext base root start) (place : OutputPlacement base start)
    (coords : CoordinatesWritten base root start written x y events original)
    (valid : (frameArea original).Valid) (sp : written.reg 2#5 = (frameArea original).base)
    (saved : ∀ p, (saveArea original).Contains p → written.mem.cells p = (savedFrame original).mem.cells p)
    (resultScope : ∀ p, (resultArea start).Contains p → root.protected p)
    (leave : let ready := execute successEdge written
      ∀ a ∈ dataEvents (callerLeave 352) ready, a.permitted ready.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (env : MemorySchedule root.protected) (tick : Nat)
    (m : Machine) (board : ScalarBoard m) (view : StateAgrees m original) :
    ∃ observed next actual,
      OpSchedule nativeInstruction NativeOp.width NativeOp.step NativeOp.accesses env tick m original observed next actual ∧
      StateAgrees next actual ∧ SystemRegistersAgree m next ∧ observed.length ≤ 23 * fieldStageBound + 384 ∧
      (∃ serial, BorrowedSailTrace root.protected original observed serial ∧ BorrowAgreement root.protected serial actual) ∧
      SuccessfulPoint original actual (start.reg 8#5) x y ∧
      (∀ p, root.protected p → ¬(resultArea start).Contains p → ¬(powerScratch start).Contains p →
        actual.mem.cells p = start.mem.cells p) ∧
      ∃ tail, observed = front ++ tail ∧ PublicTrace base original successParts tail := by
  have even : base.toNat % 2 = 0 := by have := ctx.placement.baseAligned; omega
  have after := ctx.follow coords.sail coords.stack
  have success := successEdgeSail after.wrapper coords.pc (evenSite even (by decide) coords.pc) after.rights
  let ready := execute successEdge written
  have site : ready.pc = base + 558#64 := by
    have p : ready.pc = written.pc + 6#64 := (successEdge_effect written).1
    rw [p, coords.pc, BitVec.add_assoc]
    rfl
  have returned := successLeaveSail (after.wrapper.native success) site (evenSite even (by decide) site)
    (after.rights.preserved success.permissions) leave
  let serial := execute (callerLeave 352) ready
  obtain ⟨next, actual, ran, agree, borrowed, sys⟩ :=
    (reaches.append (coords.sail.append (success.append returned))).schedule env tick original
      (BorrowAgreement.refl _ _) m board view
  change BorrowAgreement root.protected serial actual at borrowed
  obtain ⟨ret, mem, status, stack, slots⟩ := successReturn_effect written
  obtain ⟨exit, actualSP, registers⟩ := restoreDecoderSavedFrame valid sp saved ret stack slots
  have register (r : BitVec 5) : actual.reg r = serial.reg r := by simp only [CPU.reg, borrowed.registers]
  have memory : serial.mem = written.mem := mem
  have exactAt (off : Nat) (fit : off + 32 ≤ 128) :
      fieldAt actual (start.reg 8#5 + BitVec.ofNat 64 off) =
        fieldAt written (start.reg 8#5 + BitVec.ofNat 64 off) := by
    have window : (slice (resultArea start) off 32).Valid := slice_valid place.valid fit (by decide)
    apply heldField window rfl
    intro p inField
    have covered := resultScope p (slice_inside place.valid fit (by decide) p inField)
    exact (borrowed.memory p covered).symm.trans (congrArg (·.cells p) memory)
  have first : fieldAt actual (start.reg 8#5) = fieldAt written (start.reg 8#5) := by
    simpa only [BitVec.add_zero] using exactAt 0 (by decide)
  refine ⟨_, next, actual, ran, agree, sys, ?_, ⟨_, reaches.append (coords.sail.append (success.append returned)), borrowed⟩, ⟨borrowed.pc.symm.trans exit, (register _).trans status,
    (register _).trans actualSP, fun i => (register _).trans (registers i), first.trans coords.abscissa,
    (exactAt 32 (by decide)).trans coords.ordinate, (exactAt 64 (by decide)).trans coords.projectiveOne,
    (exactAt 96 (by decide)).trans coords.product⟩, ?_, ?_⟩
  · simp only [List.length_append, observePolyCode_length]
    have a := coords.count
    have b : successEdge.length + (callerLeave 352).length ≤ 95 := by decide +kernel
    omega
  · intro p held outside scratch
    exact (borrowed.memory p held).symm.trans ((congrArg (·.cells p) memory).trans (coords.frame p outside scratch))
  · have marked := PublicTrace.single (PublicPart.localControl .success (by decide) (by decide) coords.pc sp)
    have leaveTrace := PublicTrace.single (PublicPart.localControl .leave (by decide) (by decide) site
      ((successEdge_effect written).2.2.1.trans sp))
    exact ⟨_, rfl, coords.observed.append (marked.append leaveTrace)⟩

end Crypto.Ed25519.PointDecode.RISCV64
