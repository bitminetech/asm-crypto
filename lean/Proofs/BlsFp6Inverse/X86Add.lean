import Proofs.BlsFp6Inverse.X86ChildBounds
import Proofs.BlsFp6Inverse.X86InverseStage
import Proofs.BlsFp2Add.X86Result
import Proofs.BlsFp2Add.X86Trace

namespace Crypto.BlsFp6Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView savedReg)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice_valid)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.HMACSHA256 (regionSlice_valid)

namespace Add

open Crypto.BlsFp2Add.X86_64 (Boundary Grants Routes calleeAddr resume mem_layout)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem inputs {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (i : Fin 8) (a b : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨i, .add a b⟩ off) (member : (⟨i, .add a b⟩, off) ∈ stages)
    (useA : a.group ≠ .result) (useB : b.group ≠ .result)
    (useDest : (Operand.work i).group ≠ .result)
    (aCan : reduced (read (layout c.cpu) s.mem a))
    (bCan : reduced (read (layout c.cpu) s.mem b)) :
    Boundary s ∧ Grants s c.authority ∧ BlsFp2Add.X86_64.Placed s s c.authority := by
  let dst := Operand.work i
  have x0 := go.arg0 dst rfl
  have x1 := go.arg1 a rfl
  have x2 := go.arg2 b rfl
  have d : BlsFp2Add.X86_64.destination s = dst.region (layout c.cpu) := by
    change Region.mk (s.regs.get .rdi) 96 = _
    rw [x0]
    rfl
  have l : BlsFp2Add.X86_64.left s = a.region (layout c.cpu) := by
    change Region.mk (s.regs.get .rsi) 96 = _
    rw [x1]
    rfl
  have q : BlsFp2Add.X86_64.right s = b.region (layout c.cpu) := by
    change Region.mk (s.regs.get .rdx) 96 = _
    rw [x2]
    rfl
  have frame : BlsFp2Add.X86_64.scratch s = childFrame c.cpu 64 := child_frame_at go (by decide)
  have link : BlsFp2Add.X86_64.outerLink s = Crypto.HMACSHA256.regionSlice (X86_64.frame c.cpu) 1160 8 := link_slice go
  have pc : s.rip = (anchor c.cpu x86AddDelta).rip := go.pc
  have poolAddr : BlsFp2Add.X86_64.modulusTable s = shortPool c.cpu := by
    change (⟨calleeAddr s.rip + BitVec.ofNat 64 BlsFpAdd.x86ModulusOffset, 48⟩ : Region) = _
    rw [pc]
    simp only [calleeAddr, anchor, shortPool, Crypto.HMACSHA256.regionSlice,
      Crypto.BlsFp2Inverse.X86_64.pool, Crypto.BlsFpInverse.X86_64.poolArea, Crypto.BlsFpMul.X86_64.poolRegion,
      Crypto.BlsFpInverse.X86_64.multiplyAt, Crypto.BlsFp2Inverse.X86_64.inverseAt,
      Crypto.BlsFpInverse.X86_64.powAt, Crypto.BlsFpPow.X86_64.calleeBase, inverseBase,
      BitVec.add_zero, BitVec.add_assoc]
    rfl
  have img (j : BlsFp2Add.X86_64.Image) : j.address s = (Image.add j).address c.cpu := by
    cases j <;> simp only [BlsFp2Add.X86_64.Image.address, Image.address, pc, calleeAddr]
  have innerPlace : BlsFp2Add.X86_64.Placed s s c.authority := by
    constructor
    · intro j; rw [img]; exact ctx.mapped (.add j)
    · intro j; rw [img]; exact c.codeRights (.add j)
  have target : X86.canonical (calleeAddr s.rip) = true := by
    have text := ((innerPlace.code .coefficient).code 0 (by decide +kernel)).1
    simpa only [BlsFp2Add.X86_64.Image.address, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using text
  have returnOK (upper : Bool) : X86.canonical (BlsFp2Add.X86_64.resume s.rip upper) = true := by
    let off := BlsFp2Add.X86_64.callOffset upper + 5
    have fits : off < Crypto.Keccak256.byteLength BlsFp2Add.x86Instructions := by
      cases upper <;> decide +kernel
    exact ((innerPlace.code .wrapper).code off fits).1
  have onStack (p : Val) (h : (childFrame c.cpu 64).Contains p) : (X86_64.frame c.cpu).Contains p :=
    child_inside c p (child_frame_inside c (by decide) p h)
  have linkValid : (Crypto.HMACSHA256.regionSlice (X86_64.frame c.cpu) 1160 8).Valid :=
    regionSlice_valid _ _ _ (frame_valid c) (by change 1160+8 ≤ 1704; decide)
  have poolValid := short_pool_valid c
  have bnd : Boundary s := {
    live := go.live
    target := target
    lowerReturn := returnOK false
    upperReturn := returnOK true
    returnCanonical := continuation_canonical c go member
    dstValid := d.symm ▸ dst.valid (valid_layout c)
    leftValid := l.symm ▸ a.valid (valid_layout c)
    rightValid := q.symm ▸ b.valid (valid_layout c)
    poolValid := poolAddr.symm ▸ poolValid
    scratchValid := frame.symm ▸ child_frame_valid c (by decide : 64 ≤ 1160)
    returnValid := link.symm ▸ linkValid
    scratchLeft := by
      rw [frame, l]
      exact fun p h => a.outsideChild (valid_layout c) h.2 (child_frame_inside c (by decide) p h.1)
    scratchRight := by
      rw [frame, q]
      exact fun p h => b.outsideChild (valid_layout c) h.2 (child_frame_inside c (by decide) p h.1)
    scratchResult := by
      rw [frame, d]
      exact fun p h => dst.outsideChild (valid_layout c) h.2 (child_frame_inside c (by decide) p h.1)
    scratchPool := by
      rw [frame, poolAddr]
      exact fun p h => c.separated p (.inr (onStack p h.1)) (.inr (.inl (short_pool_held c p h.2)))
    scratchReturn := by
      rw [frame]
      exact child_frame_separate c go (n := 64) (by decide)
    resultPool := by
      rw [d, poolAddr]
      exact fun p h => c.separated p (output_exclusive c i p h.1) (.inr (.inl (short_pool_held c p h.2)))
    resultReturn := by
      rw [d]
      exact fun p h => dst.outsideChild (valid_layout c) h.1 (link_inside (c := c) go p h.2)
    leftAlias := by rw [d, l]; exact operand_alias (valid_layout c) i a
    rightAlias := by rw [d, q]; exact operand_alias (valid_layout c) i b
    leftBound := by rw [l]; exact aCan
    rightBound := by rw [q]; exact bCan
    pool := by
      rw [mem_layout, poolAddr, ← limbs_view]
      exact short_pool_match c ctx
  }
  refine ⟨bnd, {
    left := l.symm ▸ read_operand c a useA
    right := q.symm ▸ read_operand c b useB
    pool := poolAddr.symm ▸ fun p h => c.readConstants p (short_pool_held c p h)
    stackRead := frame.symm ▸ fun p h => c.readStack p (onStack p h)
    stackWrite := frame.symm ▸ fun p h => c.writeStack p (onStack p h)
    resultWrite := d.symm ▸ write_operand c i
    resultRead := d.symm ▸ read_operand c dst useDest
    outer := fun p h => c.readStack p (child_inside c p (link_inside (c := c) go p h))
  }, innerPlace⟩

attribute [local irreducible] BlsFp2Add.X86_64.fullRun

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem execute {base : Val} (c : Invocation base) {s : Cpu}
    (ctx : Context c.cpu s) (i : Fin 8) (a b : Operand) {off : Nat}
    (go : Entered c.cpu s ⟨i, .add a b⟩ off) (member : (⟨i, .add a b⟩, off) ∈ stages)
    (useA : a.group ≠ .result) (useB : b.group ≠ .result)
    (useDest : (Operand.work i).group ≠ .result)
    (aCan : reduced (read (layout c.cpu) s.mem a))
    (bCan : reduced (read (layout c.cpu) s.mem b)) :
    ∃ trace, Routes s c.authority trace ∧
      ChildResult c s (BlsFp2Add.X86_64.fullRun s) ⟨i, .add a b⟩ trace.events := by
  obtain ⟨boundary, grants, mapping⟩ := inputs c ctx i a b go member useA useB useDest aCan bCan
  obtain ⟨trace, walked, child⟩ := BlsFp2Add.X86_64.run boundary mapping grants
  have serial := BlsFp2Add.X86_64.serial s boundary
  let out := BlsFp2Add.X86_64.fullRun s
  have actual : Path c.cpu c.authority s trace.events out := by
    simpa only [List.append_nil] using Path.add go.pc child (.nil _)
  have x0 := go.arg0 (.work i) rfl
  have x1 := go.arg1 a rfl
  have x2 := go.arg2 b rfl
  have outside (p : Val) (awayChild : ¬(layout c.cpu).child.Contains p)
      (away : ¬((Operand.work i).region (layout c.cpu)).Contains p) :
      (byteView out.mem).cells p = (byteView s.mem).cells p := by
    have noDst : ¬(BlsFp2Add.X86_64.destination s).Contains p := by
      change ¬(Region.mk (s.regs.get .rdi) 96).Contains p
      rw [x0]
      exact away
    have noStack : ¬(BlsFp2Add.X86_64.scratch s).Contains p := fun held =>
      awayChild (child_frame_inside c (n := 64) (by decide) p (child_frame_at go (n := 64) (by decide) ▸ held))
    have same := BlsFp2Add.X86_64.outside_scratch_and_output s boundary p
      (caller_outside_delta _ boundary.dstValid p noDst)
      (caller_outside_delta _ boundary.scratchValid p noStack)
    change (byteView (BlsFp2Add.X86_64.fullRun s).mem).cells p = _
    rw [serial.memory, ← (BlsFp2Add.X86_64.upper_effect s boundary).memory]
    exact congrArg (fun v => some (none, v)) same
  have after := ctx.advance (c := c) (fun p offScope => outside p
    (fun stack => offScope (.inr (child_inside c p stack)))
    (fun result => offScope (output_exclusive c i p result)))
  refine ⟨trace, walked, ⟨actual, after, ⟨?_, ?_⟩, outside, serial.pc, serial.stack, serial.saved, serial.live⟩⟩
  · have w := BlsFp2Add.X86_64.final_words s boundary
    have numeric := BlsFp2Add.coefficients_reference _ _ boundary.leftBound boundary.rightBound
    have raw :
        ((readLimbs out.mem (s.regs.get .rdi)).value, (readLimbs out.mem (s.regs.get .rdi + 48#64)).value) =
        (BlsFp2Add.X86_64.carried s).values := congrArg Crypto.BlsFp2Add.Coefficients.values w
    unfold BlsFp2Add.reference BlsFpAdd.reference at numeric
    simp only [BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    change read (layout c.cpu) out.mem (.work i) =
      Crypto.BlsFp6Mul.add (read (layout c.cpu) s.mem a) (read (layout c.cpu) s.mem b)
    simp only [read]
    rw [← x0, ← x1, ← x2]
    exact raw.trans numeric
  · intro v apart
    exact preserved_read (valid_layout c) apart.symm outside

end Add

end Crypto.BlsFp6Inverse.X86_64
