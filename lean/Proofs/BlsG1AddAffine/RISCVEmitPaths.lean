import Proofs.BlsG1AddAffine.RISCVEmitZero
import Proofs.BlsG1AddAffine.RISCVControl

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 22000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFp12Conjugate (copyWords prefix_subset slice slice_inside)
open Crypto.BlsG1AddAffine.ARM64 (zero_field)

def montgomeryOne : Nat := 2^384 % modulus

private theorem value_of_one (m : Arm64.Memory) (dst src : Addr) :
    fieldValue (copyWords m dst src 6) dst = fieldValue m src := by
  have value := copied_field m dst src 6 0 (by decide) (by decide)
  change fieldValue _ (dst+0#64) = fieldValue m (src+0#64) at value
  simpa only [BitVec.add_zero] using value

private theorem one_pool_preserved {base : Addr} (c : Invocation base) {a b : CPU}
    (frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → b.mem.cells p = a.mem.cells p) :
    fieldValue b.mem (oneRegion c.cpu).base = fieldValue a.mem (oneRegion c.cpu).base := by
  apply congrArg Words.value
  apply read_field_agree _ c.oneValid
  intro p inside
  exact frame p (fun out => c.outOne p ⟨out,inside⟩)

private theorem part_inside {base : Addr} (c : Invocation base) {i : Nat} (fits : i+48 ≤ 144)
    (p : Addr) (hit : (slice (pointRegion (layout c.cpu).destination) i 48).Contains p) :
    (pointRegion (layout c.cpu).destination).Contains p :=
  slice_inside _ i 48 c.outputValid fits (by decide) p hit

private theorem away_of_byte {base : Addr} (c : Invocation base) {a b : CPU} {i : Nat}
    (fits : i+48 ≤ 144)
    (frame : ∀ p, ¬(slice (pointRegion (layout c.cpu).destination) i 48).Contains p → b.mem.cells p = a.mem.cells p)
    (p : Addr) (away : ¬(pointRegion (layout c.cpu).destination).Contains p) :
    b.mem.cells p = a.mem.cells p := frame p (fun hit => away (part_inside c fits p hit))

structure Emitted {base : Addr} (c : Invocation base) (s out : CPU) (value : Nat × Nat × Nat) : Prop where
  pc : out.pc = c.cpu.pc+0x270#64
  stack : out.reg 2#5 = (layout c.cpu).work
  placed : Placed c.cpu out
  value_eq : pointValue out.mem (layout c.cpu).destination = value
  frame : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p → out.mem.cells p = s.mem.cells p

structure AffineTrace {base : Addr} (c : Invocation base) (s : CPU) (events : List (List Access)) : Prop where
  fragments :
    let xy := copied .affineXY s
    let before := copied .affineZ xy
    CopyDone c s xy .affineXY ∧ CopyDone c xy before .affineZ ∧
    events = (copyTrace .affineXY s ++ copyTrace .affineZ xy) ++ observations (aesOps [jumpExit 0x96]) before

structure InverseTrace {base : Addr} (c : Invocation base) (s : CPU) (events : List (List Access)) : Prop where
  fragments :
    let x := copied .inverseX s
    let y := copied .inverseY x
    let z := zeroed y
    CopyDone c s x .inverseX ∧ CopyDone c x y .inverseY ∧ ZeroDone c y z ∧
    events = ((copyTrace .inverseX s ++ copyTrace .inverseY x) ++ zeroTrace y) ++
      observations (aesOps [jumpExit 0x17c]) z

attribute [local irreducible] copied zeroed copyTrace zeroTrace

theorem emit_affine {base : Addr} (c : Invocation base) {s : CPU} (ready : AtWrapper c.cpu s 0x5a)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true)
    (one : fieldValue s.mem (oneRegion c.cpu).base = montgomeryOne) :
    ∃ out trace, Path c.cpu s trace out ∧
      AffineTrace c s trace ∧ Emitted c s out (fieldValue s.mem (layout c.cpu).second,
        fieldValue s.mem ((layout c.cpu).second+48#64),montgomeryOne) := by
  let xy := copied .affineXY s
  obtain ⟨head, result⟩ := copy_path c (site := .affineXY)
    ⟨ready.pc,fun _ => ready.second,ready.output,ready.placed,incoming⟩
  have placed := head.keeps_placed ready.placed
  obtain ⟨sz, last⟩ := copy_path c (site := .affineZ)
    ⟨result.pc,(by intro impossible; cases impossible),result.dest,placed,fun a h => head.keeps_grant a (incoming a h)⟩
  let before := copied .affineZ xy
  have finish := jump_path ((head.append sz).keeps_placed ready.placed)
    (site := 0x96) last.pc jump_sites.1
  have xyFrame (p : Addr) (away : ¬(pointRegion (layout c.cpu).destination).Contains p) :
      xy.mem.cells p = s.mem.cells p := result.frame p (fun h => away
        (slice_inside _ 0 96 c.outputValid (by change _ ≤ 144; decide) (by decide) p h))
  have xyMemory : xy.mem = copyWords s.mem (layout c.cpu).destination (layout c.cpu).second 12 := by
    have h := result.mem
    change xy.mem = copyWords s.mem ((layout c.cpu).destination+0#64) (layout c.cpu).second 12 at h
    rwa [BitVec.add_zero] at h
  have z : fieldValue before.mem ((layout c.cpu).destination+96#64) = montgomeryOne := by
    rw [last.mem]
    exact (value_of_one _ _ _).trans ((one_pool_preserved c xyFrame).trans one)
  have x : fieldValue xy.mem (layout c.cpu).destination = fieldValue s.mem (layout c.cpu).second := by
    rw [xyMemory]
    have h := copied_field s.mem (layout c.cpu).destination (layout c.cpu).second 12 0 (by decide) (by decide)
    change fieldValue _ ((layout c.cpu).destination+0#64) = fieldValue _ ((layout c.cpu).second+0#64) at h
    simpa only [BitVec.add_zero] using h
  have y : fieldValue xy.mem ((layout c.cpu).destination+48#64) =
      fieldValue s.mem ((layout c.cpu).second+48#64) := by
    rw [xyMemory]
    exact copied_field s.mem (layout c.cpu).destination (layout c.cpu).second 12 1 (by decide) (by decide)
  have lastX := field_outside_slice c.outputValid (0 : Fin 3) (2 : Fin 3) (by decide) last.frame
  have lastY := field_outside_slice c.outputValid (1 : Fin 3) (2 : Fin 3) (by decide) last.frame
  change fieldValue _ ((layout c.cpu).destination+0#64) = fieldValue _ ((layout c.cpu).destination+0#64) at lastX
  rw [BitVec.add_zero] at lastX
  let total := (head.append sz).append finish
  exact ⟨{before with pc := c.cpu.pc+0x270#64},_,total,⟨result,last,rfl⟩,⟨rfl,last.stack.trans (result.stack.trans ready.stack),
    total.keeps_placed ready.placed, Prod.ext (lastX.trans x) (Prod.ext (lastY.trans y) z),
    fun p away => (away_of_byte c (by decide) last.frame p away).trans (xyFrame p away)⟩⟩

theorem emit_inverse {base : Addr} (c : Invocation base) {s : CPU} (ready : AtWrapper c.cpu s 0x124)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true)
    (one : fieldValue s.mem (oneRegion c.cpu).base = montgomeryOne) :
    ∃ out trace, Path c.cpu s trace out ∧ InverseTrace c s trace ∧ Emitted c s out (montgomeryOne,montgomeryOne,0) := by
  obtain ⟨first,oneX⟩ := copy_path c (site := .inverseX)
    ⟨ready.pc,(by intro impossible; cases impossible),ready.output,ready.placed,incoming⟩
  obtain ⟨second,oneY⟩ := copy_path c (site := .inverseY)
    ⟨oneX.pc,(by intro impossible; cases impossible),oneX.dest,first.keeps_placed ready.placed,
      fun a h => first.keeps_grant a (incoming a h)⟩
  let initial := first.append second
  obtain ⟨third,zeroZ⟩ := zero_path c oneY.pc oneY.dest (initial.keeps_placed ready.placed)
    (fun a h => initial.keeps_grant a (incoming a h))
  have last := jump_path ((initial.append third).keeps_placed ready.placed)
    (site := 0x17c) zeroZ.pc jump_sites.2.2
  let l := layout c.cpu
  let x := copied .inverseX s
  let y := copied .inverseY x
  let z := zeroed y
  have xValue : fieldValue x.mem l.destination = montgomeryOne := by
    have memory := oneX.mem
    change x.mem = copyWords _ (l.destination+0#64) _ _ at memory
    rw [BitVec.add_zero] at memory
    rw [memory]
    exact (value_of_one _ _ _).trans one
  have yValue : fieldValue y.mem (l.destination+48#64) = montgomeryOne := by
    rw [oneY.mem]
    exact (value_of_one _ _ _).trans ((one_pool_preserved c (away_of_byte c (by decide) oneX.frame)).trans one)
  have zValue : fieldValue z.mem (l.destination+96#64) = 0 := by
    rw [zeroZ.memory]
    exact zero_field _ _
  have afterY := field_outside_slice c.outputValid (0 : Fin 3) (1 : Fin 3) (by decide) oneY.frame
  have finalX := field_outside_slice c.outputValid (0 : Fin 3) (2 : Fin 3) (by decide) zeroZ.frame
  have finalY := field_outside_slice c.outputValid (1 : Fin 3) (2 : Fin 3) (by decide) zeroZ.frame
  have rawX := finalX.trans afterY
  change fieldValue _ (l.destination+0#64) = fieldValue _ (l.destination+0#64) at rawX
  rw [BitVec.add_zero] at rawX
  let total := (initial.append third).append last
  exact ⟨{z with pc := c.cpu.pc+0x270#64},_,total,
    ⟨oneX,oneY,zeroZ,rfl⟩,⟨rfl,zeroZ.stack.trans (oneY.stack.trans (oneX.stack.trans ready.stack)),total.keeps_placed ready.placed,
      Prod.ext (rawX.trans xValue) (Prod.ext (finalY.trans yValue) zValue), fun p outside =>
        (away_of_byte c (by decide) zeroZ.frame p outside).trans
          ((away_of_byte c (by decide) oneY.frame p outside).trans (away_of_byte c (by decide) oneX.frame p outside))⟩⟩

end Crypto.BlsG1AddAffine.RISCV64
