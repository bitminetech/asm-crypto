import Proofs.BlsG1AddAffine.ARMEmitPaths
import Proofs.BlsG1AddAffine.ARMZeroOutput

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay run_append)
open Crypto.BlsFp12Conjugate (copyWords slice slice_valid slice_inside)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFpNeg (Words)

private abbrev region (l : Layout) (i : Fin 3) := slice (pointRegion l.destination) (48*i.val) 48
private abbrev addressAt (l : Layout) (i : Fin 3) := l.destination + BitVec.ofNat 64 (48*i.val)

private theorem component_inside (l : Layout) (valid : (pointRegion l.destination).Valid) (i : Fin 3)
    (p : Word) (hit : (region l i).Contains p) : (pointRegion l.destination).Contains p :=
  slice_inside _ _ _ valid (by change 48*i.val + 48 ≤ 144; have := i.isLt; omega) (by decide) p hit

private theorem copied_one (m : Arm64.Memory) (base dst : Word) (one : fieldValue m (onePool base).base = montgomeryOne) :
    fieldValue (copyWords m dst (onePool base).base 6) dst = montgomeryOne := by
  have value := copied_field m dst (onePool base).base 6 0 (by decide) (by decide)
  change fieldValue _ (dst+0#64) = fieldValue m ((onePool base).base+0#64) at value
  simpa only [BitVec.add_zero, one] using value

private theorem pool_agree {base : Word} (c : Invocation base) {a b : Arm64.Memory}
    (frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → b.cells p = a.cells p) :
    fieldValue b (onePool base).base = fieldValue a (onePool base).base := by
  apply congrArg Words.value
  apply read_field_agree _ c.oneValid
  intro p hit
  exact frame p (fun dst => c.outOne p ⟨dst,hit⟩)

def inverseCode := writeOne 456 0 ++ writeOne 492 48 ++ zeroZ ++ [.b 420]

def emittedInverse (s : State) := runDecoded inverseCode s

theorem emit_inverse {base : Word} (c : Invocation base) {s : State}
    (ready : AtWrapper base c.cpu s 456)
    (saved : ∀ p, (savedRegion c.cpu).Contains p → s.mem.cells p =
      (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96).cells p)
    (one : fieldValue s.mem (onePool base).base = montgomeryOne) :
    ∃ events, Replay (Image.wrapper.program base) s inverseCode events (emittedInverse s) ∧
      LinkedExecution base s events (emittedInverse s) ∧
      Emitted c s (emittedInverse s) (montgomeryOne,montgomeryOne,0) := by
  let l := layout c.cpu
  let x := runDecoded (writeOne 456 0) s
  let y := runDecoded (writeOne 492 48) x
  let z := runDecoded zeroZ y
  have firstGrant : CopyReady s (onePool base).base (s.readReg64 .x19 + (0#12).zeroExtend 64) 3 := by
    rw [ready.pointers.dst]
    exact output_word_slice c (fun p h => ready.context.readable _ _ h)
      (fun p h => ready.context.writable _ _ h) 0 (by decide)
  have first := write_one s base 456 0 ready.pc firstGrant
  have firstMem : x.mem = copyWords s.mem (addressAt l 0) (onePool base).base 6 := by
    rw [first.memory,ready.pointers.dst]
    rfl
  have firstFrame (p : Word) (away : ¬(region l 0).Contains p) : x.mem.cells p = s.mem.cells p := by
    apply first.outside p
    rw [ready.pointers.dst]
    exact away
  have firstPC : x.pc = base+BitVec.ofNat 64 492 := by
    rw [first.pc,ready.pc,BitVec.add_assoc]
    rfl
  have firstDst : x.readReg64 .x19 = l.destination :=
    ((decoded_register_frame keepsPointers (writeOne 456 0) s (by decide +kernel)).regs 19 (by decide)).trans
      ready.pointers.dst
  have secondGrant : CopyReady x (onePool base).base (x.readReg64 .x19 + (48#12).zeroExtend 64) 3 := by
    rw [firstDst]
    exact output_word_slice c
      (fun p h => by rw [firstMem]; exact writeWords_canRead _ _ _ _ _ _ (ready.context.readable _ _ h))
      (fun p h => by
        rw [firstMem,copyWords,writeWords_canWrite]
        exact ready.context.writable _ _ h) 48 (by decide)
  have second := write_one x base 492 48 firstPC secondGrant
  have secondMem : y.mem = copyWords x.mem (addressAt l 1) (onePool base).base 6 := by
    rw [second.memory,firstDst]
    rfl
  have secondFrame (p : Word) (away : ¬(region l 1).Contains p) : y.mem.cells p = x.mem.cells p := by
    apply second.outside p
    rw [firstDst]
    exact away
  have secondDst : y.readReg64 .x19 = l.destination :=
    ((decoded_register_frame keepsPointers (writeOne 492 48) x (by decide +kernel)).regs 19 (by decide)).trans firstDst
  have third := zero_output y (fun i => by
    rw [secondMem,copyWords,writeWords_canWrite,firstMem,copyWords,writeWords_canWrite,secondDst]
    change s.mem.canWrite (l.destination + BitVec.ofNat 64 96 + BitVec.ofNat 64 (8 * Fin.val i)) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply caller_region_write _ _ c.outputValid (fun p h => ready.context.writable _ _ (c.writeOutput p h))
    change 96 + 8 * Fin.val i + 8 ≤ 144
    have := i.isLt
    omega)
  have thirdMem : z.mem = writeWords y.mem (addressAt l 2) (fun _ => 0) 6 := by
    rw [third.memory,secondDst]
    rfl
  have thirdFrame (p : Word) (away : ¬(region l 2).Contains p) : z.mem.cells p = y.mem.cells p := by
    rw [thirdMem]
    apply writeWords_outside
    exact caller_outside_delta _ (slice_valid _ _ _ c.outputValid
      (by change 96+48 ≤ 144; decide) (by decide)) p away
  have form : emittedInverse s = z.setPC (z.pc+420#64) := by
    unfold emittedInverse inverseCode
    simp only [run_append]
    rfl
  have live : (emittedInverse s).status = .Running := by
    rw [form]
    exact third.live.trans (second.live.trans (first.live.trans ready.live))
  have pc : (emittedInverse s).pc = base+964#64 := by
    rw [form]
    change z.pc+420#64 = _
    rw [third.pc,second.pc,firstPC]
    simp [BitVec.add_assoc]
  have stack : (emittedInverse s).sp = (layout c.cpu).work := by
    rw [form]
    exact third.stack.trans (second.stack.trans (first.stack.trans ready.pointers.work))
  have frame (p : Word) (outside : ¬(pointRegion l.destination).Contains p) :
      (emittedInverse s).mem.cells p = s.mem.cells p := by
    rw [form]
    have away (i : Fin 3) : ¬(region l i).Contains p :=
      fun h => outside (component_inside l c.outputValid i p h)
    exact (thirdFrame p (away 2)).trans ((secondFrame p (away 1)).trans (firstFrame p (away 0)))
  have firstValue : fieldValue x.mem (addressAt l 0) = montgomeryOne := by
    rw [firstMem]
    exact copied_one s.mem base _ one
  have secondValue : fieldValue y.mem (addressAt l 1) = montgomeryOne := by
    rw [secondMem]
    exact copied_one x.mem base _ ((pool_agree c (fun p away => firstFrame p
      (fun h => away (component_inside l c.outputValid 0 p h)))).trans one)
  have thirdValue : fieldValue z.mem (addressAt l 2) = 0 := by rw [thirdMem]; exact zero_field _ _
  have carryX := field_outside_slice c.outputValid (0 : Fin 3) (1 : Fin 3) (by decide) secondFrame
  have finalX := field_outside_slice c.outputValid (0 : Fin 3) (2 : Fin 3) (by decide) thirdFrame
  have finalY := field_outside_slice c.outputValid (1 : Fin 3) (2 : Fin 3) (by decide) thirdFrame
  have value : pointValue (emittedInverse s).mem l.destination = (montgomeryOne,montgomeryOne,0) := by
    rw [form]
    have firstCoord := finalX.trans (carryX.trans firstValue)
    change fieldValue z.mem (l.destination+0#64) = montgomeryOne at firstCoord
    rw [BitVec.add_zero] at firstCoord
    exact Prod.ext firstCoord (Prod.ext (finalY.trans secondValue) thirdValue)
  obtain ⟨ev,replay,path⟩ := replay_local (operations := inverseCode)
    local_sites.2.2.2.2.2.2.2.2.1 ready.pc ready.code live
  exact ⟨ev,replay,path,⟨⟨stack,pc,live,(fun i => path.keeps_code (ready.code i)), fun p h =>
    (frame p (fun hit => c.stackOutput p ⟨saved_inside c p h,hit⟩)).trans (saved p h)⟩,value,frame⟩⟩

end Crypto.BlsG1AddAffine.ARM64
