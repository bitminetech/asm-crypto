import Proofs.KzgValidateG1.ARMRoute
import Proofs.KzgValidateG1.ARMStores

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State Instr)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses caller_region_write
  caller_region_read caller_outside_delta runDecoded addWithCarry64_add)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG2Add.ARM64 (CopyReady)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsG1Uncompress.ARM64 (copyOneEvents setupEvents literalArea words_of_same_cells)
open Crypto.BlsG1Uncompress (infinity_stored_values)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords writeWords_canWrite writeWords_word writeWords_outside frameMem)
open Crypto.Poly1305.ARM64 (addImm run_append checkStraightLine)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)

def zeroPair : Instr := .stp .W64 .xzr .xzr (.PostIndex .x12 16)
def zeroCode : List Instr := addImm .x12 .x20 96 :: List.replicate 3 zeroPair

def zeroDest (s : State) : Address := s.readReg64 .x20 + 96#64

def zeroCoordinateEvents (pc sp dest : Address) : List InstructionObservation :=
  let writes (offset : Address) (p : Address) : InstructionObservation :=
    ⟨pc + offset, pc + (offset + 4#64), sp, sp, [⟨true, p, 8⟩, ⟨true, p + 8#64, 8⟩]⟩
  [⟨pc, pc + 4#64, sp, sp, []⟩, writes 4 dest, writes 8 (dest + 16#64), writes 12 (dest + 32#64)]

structure ZeroFacts (s out : State) : Prop where
  memory : out.mem = writeWords s.mem (zeroDest s) (fun _ => 0) 6
  pc : out.pc = s.pc + 16#64
  stack : out.sp = s.sp
  live : out.status = s.status
  observations : decodedEvents zeroCode s = zeroCoordinateEvents s.pc s.sp (zeroDest s)

set_option maxRecDepth 17000 in
set_option maxHeartbeats 4500000 in
theorem zero_facts (s : State)
    (g0 : s.mem.canWrite (zeroDest s) 8 = true)
    (g1 : s.mem.canWrite (zeroDest s + 8#64) 8 = true)
    (g2 : s.mem.canWrite (zeroDest s + 16#64) 8 = true)
    (g3 : s.mem.canWrite (zeroDest s + 24#64) 8 = true)
    (g4 : s.mem.canWrite (zeroDest s + 32#64) 8 = true)
    (g5 : s.mem.canWrite (zeroDest s + 40#64) 8 = true) : ZeroFacts s (runDecoded zeroCode s) := by
  simp (config := {decide := true}) [zeroDest, State.readReg64, Arm64.RegFile.read, BitVec.add_assoc] at g0 g1 g2 g3 g4 g5
  constructor <;>
    simp (config := {decide := true}) [zeroCode, zeroPair, addImm, runDecoded, writeWords, zeroDest,
      decodedEvents, zeroCoordinateEvents, instructionObservation, dataAccesses,
      Arm64.execInstWithSvc, Arm64.execStp, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.Memory.writeSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.setMem, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, addWithCarry64_add,
      Crypto.ARM64.Imported.canWrite_write64, BitVec.add_assoc, g0, g1, g2, g3, g4, g5]


def setOK : Instr := .moveWide .W64 .MOVZ .x0 0 0

private theorem put_ok (s : State) :
    runDecoded [setOK] s = (s.writeReg64 .x0 0).advancePC := by
  simp [setOK, runDecoded, Arm64.execInstWithSvc, Arm64.execMoveWide, State.writeReg,
    State.writeReg64, State.advancePC, Arm64.RegFile.write]

private theorem put_ok_events (s : State) :
    decodedEvents [setOK] s = setupEvents s.sp s.pc 1 := by
  change [instructionObservation setOK s] = _
  change ([⟨s.pc, (runDecoded [setOK] s).pc, s.sp, (runDecoded [setOK] s).sp, []⟩] :
    List InstructionObservation) = _
  rw [put_ok]
  rfl

theorem one_area (base : Address) :
    literalArea (BlsKeyValidatePoint.ARM64.parserBase (pointBase base)) .one =
      copiedRegion (oneAddress base) 6 := by
  simp only [literalArea, BlsKeyValidatePoint.ARM64.parserBase, pointBase, oneAddress, copiedRegion]
  apply congrArg (fun addr => Region.mk addr 48)
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem xy_shape (c : InfinityCoordinate) :
    checkStraightLine wrapper c.offset (copyOne c.offset c.displacement) = true := by
  cases c <;> decide +kernel

private theorem zero_ok_shape : checkStraightLine wrapper 188 (zeroCode ++ [setOK]) = true := by decide +kernel

private def xyCoord (s : State) (c : InfinityCoordinate) :=
  regionSlice (output s) c.displacement.toNat 48

private def zCoord (s : State) := regionSlice (output s) 96 48

private theorem xy_region (s t : State) (c : InfinityCoordinate)
    (ptr : t.readReg64 .x20 = s.readReg64 .x1) :
    copiedRegion (c.dest t) 6 = xyCoord s c := by
  cases c <;> simp [InfinityCoordinate.dest, InfinityCoordinate.displacement, xyCoord, regionSlice,
    output, ptr, copiedRegion]

private theorem z_region (s t : State) (ptr : t.readReg64 .x20 = s.readReg64 .x1) :
    copiedRegion (zeroDest t) 6 = zCoord s := by simp [zeroDest, zCoord, copiedRegion, regionSlice, output, ptr]

private theorem xy_fits (c : InfinityCoordinate) : c.displacement.toNat + 48 ≤ 144 := by cases c <;> decide

private theorem pointer_kept (c : InfinityCoordinate) (s : State) :
    (runDecoded (copyOne c.offset c.displacement) s).readReg64 .x20 = s.readReg64 .x20 := by
  let keep : Nat → Bool := fun i => i == 20
  have check : (copyOne c.offset c.displacement).all (Crypto.AES128CTR.ARM64.preservesRegisters keep) = true := by
    cases c <;> decide +kernel
  exact (decoded_register_frame keep _ s check).regs 20 (by decide)

private theorem imageOneBytes :
    (BlsG1Uncompress.ARM64.imageLiteralWords .one).bytes = nativeOne := by decide +kernel

private theorem point_eq (m : Arm64.Memory) (a : Address)
    (x : (readWords m a).bytes = nativeOne)
    (y : (readWords m (a + 48#64)).bytes = nativeOne)
    (z : (readWords m (a + 96#64)).bytes = EthLib.Base.ByteOrder.toLE 48 0) :
    BlsG1Double.readPoint m a = infinityPoint := by
  unfold BlsG1Double.readPoint infinityPoint
  rw [x, y, z]

structure InfinityStage (base : Address) (s t : State) : Prop where
  pc : t.pc = base + 208#64
  sp : t.sp = s.sp - 96#64
  status : t.readReg64 .x0 = 0
  live : t.status = .Running
  point : BlsG1Double.readPoint t.mem (output s).base = infinityPoint
  outside : ∀ p, ¬(output s).Contains p → t.mem.cells p = (frameMem s 96#64).cells p

def infinityTrace (base sp destination : Address) : List InstructionObservation :=
  copyOneEvents (base + 116#64) sp (oneAddress base) destination ++
    copyOneEvents (base + 152#64) sp (oneAddress base) (destination + 48#64) ++
    (zeroCoordinateEvents (base + 188#64) sp (destination + 96#64) ++ setupEvents sp (base + 204#64) 1)

set_option maxHeartbeats 15000000 in
theorem write_infinity {base : Address} {s t : State} (r : Resources base s) (f : Front base s t)
    (yes : f.infinity = true) :
    ∃ u, LinkedExecution (imageAt base) t (infinityTrace base (s.sp - 96#64) (output s).base) u ∧
      InfinityStage base s u := by
  have sourceValid : (copiedRegion (oneAddress base) 6).Valid := one_area base ▸ r.parser.literalValid .one
  have sourceRead (p : Address) (hit : (copiedRegion (oneAddress base) 6).Contains p) :
      s.mem.canRead p 1 = true := r.parser.literalRead .one p (one_area base ▸ hit)
  have sourceShared (p : Address) (hit : (copiedRegion (oneAddress base) 6).Contains p) :
      (scopeAt base s).shared p := .inr (.inr (.inr (.inr (.inl ⟨.one, one_area base ▸ hit⟩))))
  have xyInside (c : InfinityCoordinate) (p : Address) (hit : (xyCoord s c).Contains p) :
      (output s).Contains p := regionSlice_inside _ _ _ r.outputValid (xy_fits c) p hit
  have xyValid (c : InfinityCoordinate) : (xyCoord s c).Valid :=
    regionSlice_valid _ _ _ r.outputValid (xy_fits c)
  have zInside (p : Address) (hit : (zCoord s).Contains p) : (output s).Contains p :=
    regionSlice_inside _ _ _ r.outputValid (by decide : 96 + 48 ≤ 144) p hit
  have zValid : (zCoord s).Valid := regionSlice_valid _ _ _ r.outputValid (by decide : 96 + 48 ≤ 144)
  have ready {v : State} {ev} (run : LinkedExecution (imageAt base) s ev v)
      (ptr : v.readReg64 .x20 = s.readReg64 .x1) (c : InfinityCoordinate) :
      CopyReady v (oneAddress base) (c.dest v) 3 := by
    have xy := xy_region s v c ptr
    refine ⟨sourceValid, xy.symm ▸ xyValid c, ?_, ?_, ?_⟩
    · intro p hit
      exact r.outputSeparate p (xyInside c p (xy ▸ hit.1)) (.inl (sourceShared p hit.2))
    · intro i
      exact keeps_read run _ _ (caller_region_read _ _ sourceValid sourceRead _ _
        (by have hi := i.isLt; change 8 * i.val + 8 ≤ 48; omega))
    · intro i
      have dst := congrArg Region.base xy
      change c.dest v = _ at dst
      rw [dst]
      exact keeps_write run _ _ (caller_region_write _ _ (xyValid c)
        (fun p hit => r.outputWrite p (xyInside c p hit)) _ _
        (by have hi := i.isLt; change 8 * i.val + 8 ≤ 48; omega))
  have posX : t.pc = base + BitVec.ofNat 64 InfinityCoordinate.x.offset := by simpa [yes, InfinityCoordinate.offset] using f.pc
  let a := runDecoded (copyOne InfinityCoordinate.x.offset InfinityCoordinate.x.displacement) t
  have rx := ready f.run f.output .x
  have x := copy_one_effect .x base t posX rx
  have tx := segment (xy_shape .x) posX (f.run.keeps_code r.outerImage) (x.live.trans f.live)
  have ptrA : a.readReg64 .x20 = s.readReg64 .x1 := (pointer_kept .x t).trans f.output
  have posY : a.pc = base + BitVec.ofNat 64 InfinityCoordinate.y.offset := by rw [x.pc, posX, BitVec.add_assoc]; rfl
  let b := runDecoded (copyOne InfinityCoordinate.y.offset InfinityCoordinate.y.displacement) a
  have ry := ready (f.run.append tx) ptrA .y
  have y := copy_one_effect .y base a posY ry
  have ty := segment (xy_shape .y) posY ((f.run.append tx).keeps_code r.outerImage) (y.live.trans (x.live.trans f.live))
  have ptrB : b.readReg64 .x20 = s.readReg64 .x1 := (pointer_kept .y a).trans ptrA
  have posZ : b.pc = base + BitVec.ofNat 64 188 := by rw [y.pc, posY, BitVec.add_assoc]; rfl
  have all := (f.run.append tx).append ty
  have zw (off : Nat) (fits : off + 8 ≤ 48) :
      b.mem.canWrite (zeroDest b + BitVec.ofNat 64 off) 8 = true := by
    have dst := congrArg Region.base (z_region s b ptrB)
    change zeroDest b = _ at dst
    rw [dst]
    exact keeps_write all _ _ (caller_region_write _ _ zValid (fun p hit => r.outputWrite p (zInside p hit)) _ _ fits)
  let z := runDecoded zeroCode b
  have fz := zero_facts b (by simpa using zw 0 (by decide)) (zw 8 (by decide)) (zw 16 (by decide))
    (zw 24 (by decide)) (zw 32 (by decide)) (zw 40 (by decide))
  let u := runDecoded (zeroCode ++ [setOK]) b
  have put : u = (z.writeReg64 .x0 0).advancePC := by
    change runDecoded (zeroCode ++ [setOK]) b = _
    rw [run_append, put_ok]
  have uLive : u.status = .Running := by rw [put]; exact fz.live.trans (y.live.trans (x.live.trans f.live))
  have rz := segment zero_ok_shape posZ (all.keeps_code r.outerImage) uLive
  have aSp : a.sp = s.sp - 96#64 := x.stack.trans f.stack
  have bSp : b.sp = s.sp - 96#64 := y.stack.trans aSp
  have destX : InfinityCoordinate.x.dest t = (output s).base := by simp [InfinityCoordinate.dest, InfinityCoordinate.displacement, output, f.output]
  have destY : InfinityCoordinate.y.dest a = (output s).base + 48#64 := by
    simp [InfinityCoordinate.dest, InfinityCoordinate.displacement, output, ptrA]
  have destZ : zeroDest b = (output s).base + 96#64 := by simp [zeroDest, ptrB, output]
  have dex := copy_one_observations .x base t posX rx
  have dey := copy_one_observations .y base a posY ry
  have dez : decodedEvents (zeroCode ++ [setOK]) b =
      zeroCoordinateEvents (base + 188#64) (s.sp - 96#64) ((output s).base + 96#64) ++
        setupEvents (s.sp - 96#64) (base + 204#64) 1 := by
    rw [decodedEvents_append, fz.observations, put_ok_events, fz.pc, fz.stack, posZ, bSp, destZ, BitVec.add_assoc]
    rfl
  rw [dex, posX, f.stack, destX] at tx
  rw [dey, posY, aSp, destY] at ty
  rw [dez] at rz
  refine ⟨u, ?_, ⟨?_, ?_, ?_, uLive, ?_, ?_⟩⟩
  · exact tx.append (ty.append rz)
  · rw [put]
    change z.pc + 4#64 = _
    rw [fz.pc, posZ, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  · rw [put]
    exact fz.stack.trans bSp
  · rw [put]
    rfl
  · let dst := (output s).base
    have xReg : copiedRegion dst 6 = xyCoord s .x := by
      change copiedRegion (output s).base 6 = _
      rw [← destX]
      exact xy_region s t .x f.output
    have yReg : copiedRegion (dst + 48#64) 6 = xyCoord s .y := by
      change copiedRegion ((output s).base + 48#64) 6 = _
      rw [← destY]
      exact xy_region s a .y ptrA
    have zReg : copiedRegion (dst + 96#64) 6 = zCoord s := by
      change copiedRegion ((output s).base + 96#64) 6 = _
      rw [← destZ]
      exact z_region s b ptrB
    have srcFrame (p : Address) (hit : (copiedRegion (oneAddress base) 6).Contains p) :
        t.mem.cells p = s.mem.cells p := by
      apply f.frame
      intro hs
      exact r.stackSeparate p (regionSlice_inside _ _ _ (stack_valid r.stackSpace)
        (by decide : 2640 + 96 ≤ 2736) p hs) (sourceShared p hit)
    have oneValue : (readWords t.mem (oneAddress base)).bytes = nativeOne := by
      rw [show readWords t.mem (oneAddress base) = readWords s.mem (oneAddress base) from
        words_of_same_cells (copiedRegion (oneAddress base) 6) sourceValid (show 48 ≤ 48 by decide) srcFrame]
      have literal := r.parser.literals.words .one
      rw [one_area] at literal
      change readWords s.mem (oneAddress base) = _ at literal
      rw [literal]
      exact imageOneBytes
    have values := infinity_stored_values t.mem (oneAddress base) dst (dst + 48#64) (dst + 96#64)
      sourceValid (show (copiedRegion dst 6).Valid from xReg.symm ▸ xyValid .x)
      (show (copiedRegion (dst + 48#64) 6).Valid from yReg.symm ▸ xyValid .y) (zReg.symm ▸ zValid)
      (xReg.symm ▸ xyValid .x) (yReg.symm ▸ xyValid .y) ?_ ?_ ?_ ?_
    · rw [put]
      change BlsG1Double.readPoint z.mem dst = _
      have ma : a.mem = copyWords t.mem dst (oneAddress base) 6 := by
        change _ = copyWords _ (output s).base _ _
        rw [← destX]
        exact x.memory
      have mb : b.mem = copyWords a.mem (dst + 48#64) (oneAddress base) 6 := by
        change _ = copyWords _ ((output s).base + 48#64) _ _
        rw [← destY]
        exact y.memory
      have mz : z.mem = writeWords b.mem (dst + 96#64) (fun _ => 0) 6 := by
        change _ = writeWords _ ((output s).base + 96#64) _ _
        rw [← destZ]
        exact fz.memory
      rw [mz, mb, ma]
      exact point_eq _ dst (values.1.trans oneValue) (values.2.1.trans oneValue) values.2.2
    · intro p hit caught
      exact r.outputSeparate p (xyInside .x p ((show (xyCoord s .x).Contains p from xReg ▸ (show (copiedRegion dst 6).Contains p from caught)))) (.inl (sourceShared p hit))
    · intro p hit caught
      exact regionSlices_disjoint _ _ _ _ _ r.outputValid (by decide : 0 + 48 ≤ 48)
        (by decide : 48 + 48 ≤ 144) p ⟨(show (xyCoord s .x).Contains p from xReg ▸ (show (copiedRegion dst 6).Contains p from hit)), (show (xyCoord s .y).Contains p from yReg ▸ (show (copiedRegion (dst + 48#64) 6).Contains p from caught))⟩
    · intro p hit caught
      exact regionSlices_disjoint _ _ _ _ _ r.outputValid (by decide : 0 + 48 ≤ 96)
        (by decide : 96 + 48 ≤ 144) p ⟨(show (xyCoord s .x).Contains p from xReg ▸ (show (copiedRegion dst 6).Contains p from hit)), (show (zCoord s).Contains p from zReg ▸ (show (copiedRegion (dst + 96#64) 6).Contains p from caught))⟩
    · intro p hit caught
      exact regionSlices_disjoint _ _ _ _ _ r.outputValid (by decide : 48 + 48 ≤ 96)
        (by decide : 96 + 48 ≤ 144) p ⟨(show (xyCoord s .y).Contains p from yReg ▸ (show (copiedRegion (dst + 48#64) 6).Contains p from hit)), (show (zCoord s).Contains p from zReg ▸ (show (copiedRegion (dst + 96#64) 6).Contains p from caught))⟩
  · intro p outside
    rw [put]
    change z.mem.cells p = _
    have zb := z_region s b ptrB
    have outsideZ : ¬(copiedRegion (zeroDest b) 6).Contains p := by
      rw [zb]
      exact fun hit => outside (zInside p hit)
    have zFrame : (writeWords b.mem (zeroDest b) (fun _ => 0) 6).cells p = b.mem.cells p :=
      writeWords_outside _ _ _ _ p (caller_outside_delta _ (zb.symm ▸ zValid) p outsideZ)
    have yFrame : b.mem.cells p = a.mem.cells p := by
      apply y.outside p
      rw [xy_region s a .y ptrA]
      exact fun hit => outside (xyInside .y p hit)
    have xFrame : a.mem.cells p = t.mem.cells p := by
      apply x.outside p
      rw [xy_region s t .x f.output]
      exact fun hit => outside (xyInside .x p hit)
    rw [fz.memory]
    exact zFrame.trans (yFrame.trans (xFrame.trans (congrArg (fun m : Arm64.Memory => m.cells p) f.memory)))

end Crypto.KzgValidateG1.ARM64
