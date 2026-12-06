import Proofs.BlsG1AddAffine.X86EmitXY
import Proofs.BlsG1AddAffine.X86EmitZero
import Proofs.BlsG1AddAffine.X86Jump

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords prefix_subset slice slice_valid slice_inside)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsG1AddAffine.ARM64 (zero_field)

def montgomeryOne : Nat := 2^384 % modulus

private theorem value_of_one (m : Arm64.Memory) (dst src : Val) :
    fieldValue (copyWords m dst src 6) dst = fieldValue m src := by
  have value := copied_field m dst src 6 0 (by decide) (by decide)
  change fieldValue _ (dst+0#64) = fieldValue m (src+0#64) at value
  simpa only [BitVec.add_zero] using value

private theorem cell_frame {a b : Cpu} {r : Region}
    (frame : ∀ p, ¬r.Contains p → b.mem.read p = a.mem.read p) :
    ∀ p, ¬r.Contains p → (byteView b.mem).cells p = (byteView a.mem).cells p := by
  intro p away
  simp only [byteView,Arm64.Memory.ofFn,frame p away]

private theorem one_pool_preserved {base : Val} (c : Invocation base) {a b : Cpu}
    (frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → b.mem.read p = a.mem.read p) :
    fieldValue (byteView b.mem) (oneRegion base).base = fieldValue (byteView a.mem) (oneRegion base).base := by
  apply congrArg Words.value
  apply read_field_agree _ (slice_valid _ 56 48 c.poolValid (by change _ ≤ 104; decide) (by decide))
  intro p inside
  exact cell_frame frame p (fun out => c.outPool p ⟨out,
    slice_inside _ 56 48 c.poolValid (by change _ ≤ 104; decide) (by decide) p inside⟩)

private theorem part_inside {base : Val} (c : Invocation base) {i : Nat} (fits : i+48 ≤ 144)
    (p : Val) (hit : (slice (pointRegion (layout c.cpu).destination) i 48).Contains p) :
    (pointRegion (layout c.cpu).destination).Contains p :=
  slice_inside _ i 48 c.outputValid fits (by decide) p hit

private theorem away_of_byte {base : Val} (c : Invocation base) {a b : Cpu} {i : Nat}
    (fits : i+48 ≤ 144)
    (frame : ∀ p, ¬(slice (pointRegion (layout c.cpu).destination) i 48).Contains p → b.mem.read p = a.mem.read p)
    (p : Val) (away : ¬(pointRegion (layout c.cpu).destination).Contains p) :
    b.mem.read p = a.mem.read p := frame p (fun h => away (part_inside c fits p h))

structure Emitted {base : Val} (c : Invocation base) (s out : Cpu) (value : Nat × Nat × Nat) : Prop where
  pc : out.rip = base+0x679#64
  stack : out.regs.get .rsp = (layout c.cpu).work
  live : out.ms = none
  placed : Placed base out
  value_eq : pointValue (byteView out.mem) (layout c.cpu).destination = value
  frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → out.mem.read p = s.mem.read p

structure AffineTrace {base : Val} (c : Invocation base) (s : Cpu) (events : List Event) : Prop where
  fragments :
    let xy := affineCopied s
    let before := execute (emitOneCode 0x102 96) xy
    AffineCopyDone c s xy ∧ OneWritten c xy before 0x102 96 ∧
    events = (wrapperEvents affineCopy s ++ wrapperEvents (emitOneCode 0x102 96) xy) ++
      wrapperEvents [jump 0x13b 0x679] before

structure InverseTrace {base : Val} (c : Invocation base) (s : Cpu) (events : List Event) : Prop where
  fragments :
    let x := execute (emitOneCode 0x289 0) s
    let y := execute (emitOneCode 0x2c1 48) x
    let z := execute emitZeroCode y
    OneWritten c s x 0x289 0 ∧ OneWritten c x y 0x2c1 48 ∧ ZeroWritten c y z ∧
    events = ((wrapperEvents (emitOneCode 0x289 0) s ++ wrapperEvents (emitOneCode 0x2c1 48) x) ++
      wrapperEvents emitZeroCode y) ++ wrapperEvents [jump 0x32a 0x679] z

theorem emit_affine {base : Val} (c : Invocation base) {s : Cpu} (ready : AtWrapper c s 0x53)
    (one : fieldValue (byteView s.mem) (oneRegion base).base = montgomeryOne) :
    ∃ out trace, LinkedReplay (family base) c.authority s trace out ∧
      AffineTrace c s trace ∧ Emitted c s out (fieldValue (byteView s.mem) (layout c.cpu).second,
        fieldValue (byteView s.mem) ((layout c.cpu).second+48#64),montgomeryOne) := by
  let xy := affineCopied s
  obtain ⟨head, result⟩ := copy_affine_path c
    ⟨ready.ready.pc,ready.ready.pointers.workspace,ready.ready.pointers.destination,
      ready.ready.pointers.second,ready.ready.live,ready.ready.placed⟩
  have placed := ready.ready.placed.after head c.codeRights
  obtain ⟨sz, last⟩ := emit_one c one_sites.1 result.pc result.dest result.live placed (by decide)
  let before := execute (emitOneCode 0x102 96) xy
  have jumpCode : checkFragment 0x13b [jump 0x13b 0x679] = true := by decide +kernel
  obtain ⟨finish, loaded⟩ := can_jump c (show before.rip = base+BitVec.ofNat 64 0x13b from last.pc)
    last.live last.placed jumpCode
  have xyFrame (p : Val) (away : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      xy.mem.read p = s.mem.read p := result.frame p (fun h => away (prefix_subset (by decide : 12 ≤ 18) h))
  have z : fieldValue (byteView before.mem) ((layout c.cpu).destination+96#64) = montgomeryOne := by
    rw [last.mem]
    exact (value_of_one _ _ _).trans ((one_pool_preserved c xyFrame).trans one)
  have x : fieldValue (byteView xy.mem) (layout c.cpu).destination = fieldValue (byteView s.mem) (layout c.cpu).second := by
    rw [result.memory]
    have h := copied_field (byteView s.mem) (layout c.cpu).destination (layout c.cpu).second 12 0 (by decide) (by decide)
    change fieldValue _ ((layout c.cpu).destination+0#64) = fieldValue _ ((layout c.cpu).second+0#64) at h
    simpa only [BitVec.add_zero] using h
  have y : fieldValue (byteView xy.mem) ((layout c.cpu).destination+48#64) =
      fieldValue (byteView s.mem) ((layout c.cpu).second+48#64) := by
    rw [result.memory]
    exact copied_field (byteView s.mem) (layout c.cpu).destination (layout c.cpu).second 12 1 (by decide) (by decide)
  have lastX := field_outside_slice c.outputValid (0 : Fin 3) (2 : Fin 3) (by decide) (cell_frame last.frame)
  have lastY := field_outside_slice c.outputValid (1 : Fin 3) (2 : Fin 3) (by decide) (cell_frame last.frame)
  change fieldValue _ ((layout c.cpu).destination+0#64) = fieldValue _ ((layout c.cpu).destination+0#64) at lastX
  rw [BitVec.add_zero] at lastX
  exact ⟨_,_,(head.append sz).append finish,⟨result,last,rfl⟩,⟨rfl,last.stack.trans (result.stack.trans ready.ready.pointers.workspace),
    last.live,loaded, Prod.ext (lastX.trans x) (Prod.ext (lastY.trans y) z),
    fun p away => (away_of_byte c (by decide) last.frame p away).trans (xyFrame p away)⟩⟩

theorem emit_inverse {base : Val} (c : Invocation base) {s : Cpu} (ready : AtWrapper c s 0x289)
    (one : fieldValue (byteView s.mem) (oneRegion base).base = montgomeryOne) :
    ∃ out trace, LinkedReplay (family base) c.authority s trace out ∧
      InverseTrace c s trace ∧ Emitted c s out (montgomeryOne,montgomeryOne,0) := by
  obtain ⟨first,oneX⟩ := emit_one c one_sites.2.1 ready.ready.pc ready.ready.pointers.destination
    ready.ready.live ready.ready.placed (by decide)
  obtain ⟨second,oneY⟩ := emit_one c one_sites.2.2 oneX.pc oneX.dest oneX.live oneX.placed (by decide)
  obtain ⟨third,zeroZ⟩ := emit_zero c oneY.pc oneY.dest oneY.live oneY.placed
  have jumpCode : checkFragment 0x32a [jump 0x32a 0x679] = true := by decide +kernel
  obtain ⟨last,loaded⟩ := can_jump c (off := 0x32a) zeroZ.pc zeroZ.live zeroZ.placed jumpCode
  let l := layout c.cpu
  let x := execute (emitOneCode 0x289 0) s
  let y := execute (emitOneCode 0x2c1 48) x
  let z := execute emitZeroCode y
  have xValue : fieldValue (byteView x.mem) l.destination = montgomeryOne := by
    have memory := oneX.mem
    change byteView x.mem = copyWords _ (l.destination+0#64) _ _ at memory
    rw [BitVec.add_zero] at memory
    rw [memory]
    exact (value_of_one _ _ _).trans one
  have yValue : fieldValue (byteView y.mem) (l.destination+48#64) = montgomeryOne := by
    rw [oneY.mem]
    exact (value_of_one _ _ _).trans ((one_pool_preserved c (away_of_byte c (by decide) oneX.frame)).trans one)
  have zValue : fieldValue (byteView z.mem) (l.destination+96#64) = 0 := by
    rw [zeroZ.mem]
    exact zero_field _ _
  have afterY := field_outside_slice c.outputValid (0 : Fin 3) (1 : Fin 3) (by decide) (cell_frame oneY.frame)
  have finalX := field_outside_slice c.outputValid (0 : Fin 3) (2 : Fin 3) (by decide) (cell_frame zeroZ.frame)
  have finalY := field_outside_slice c.outputValid (1 : Fin 3) (2 : Fin 3) (by decide) (cell_frame zeroZ.frame)
  have rawX := finalX.trans afterY
  change fieldValue _ (l.destination+0#64) = fieldValue _ (l.destination+0#64) at rawX
  rw [BitVec.add_zero] at rawX
  exact ⟨_,_,((first.append second).append third).append last,⟨oneX,oneY,zeroZ,rfl⟩,
    ⟨rfl,zeroZ.stack.trans (oneY.stack.trans (oneX.stack.trans ready.ready.pointers.workspace)),zeroZ.live,loaded,
      Prod.ext (rawX.trans xValue) (Prod.ext (finalY.trans yValue) zValue), fun p outside =>
        (away_of_byte c (by decide) zeroZ.frame p outside).trans
          ((away_of_byte c (by decide) oneY.frame p outside).trans (away_of_byte c (by decide) oneX.frame p outside))⟩⟩

end Crypto.BlsG1AddAffine.X86_64
