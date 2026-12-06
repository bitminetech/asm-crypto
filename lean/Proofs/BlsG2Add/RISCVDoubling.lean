import Proofs.BlsG2Add.RISCVPlanRun
import Proofs.BlsG2Add.RISCVMul
import Proofs.BlsG2Add.Output
import Proofs.BlsG2Double.RISCVSerial

set_option autoImplicit false
set_option maxRecDepth 17000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (BorrowScope Region)
open Crypto.BlsG2Double (pointRegion pointValue readPoint)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restrictMem restricted_scope restricted_exec
  restrict_reads restrict_writes)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice child_code)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure AtDouble {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = (doubleAnchor c.cpu).pc
  linked : (s.reg 1).toNat % 2 = 0
  stack : s.reg 2 = (layout c.cpu).work
  dst : s.reg 10 = (layout c.cpu).work
  src : s.reg 11 = (layout c.cpu).first
  places : Placed c.cpu s
  context : Context c.cpu s
  canonical : ∀ i, reduced (inputValue (layout c.cpu) s.mem false i)

def doubleRegion (s : CPU) : Region := pointRegion (layout s).work

theorem double_output_slice (s : CPU) : doubleRegion s = slice (stackRegion s) 1456 288 := by
  change Region.mk (s.reg 2-1168#64) 288 = Region.mk (s.reg 2-2624#64+1456#64) 288
  apply congrArg (fun p => Region.mk p 288)
  bv_omega

theorem double_stack {base : Addr} {c : Invocation base} {s : CPU} (ready : AtDouble c s) :
    BlsG2Double.RISCV64.stackRegion s = slice (stackRegion c.cpu) 656 800 := by
  change Region.mk (s.reg 2-800#64) 800 = Region.mk (c.cpu.reg 2-2624#64+656#64) 800
  rw [ready.stack]
  apply congrArg (fun p => Region.mk p 800)
  change c.cpu.reg 2-1168#64-800#64 = _
  bv_omega

private theorem work_alignment {base : Addr} (c : Invocation base) :
    (layout c.cpu).work.toNat % 16 = 0 := wrapper_stack_aligned c

noncomputable def doubleInvocation {base : Addr} (c : Invocation base) {s : CPU} (ready : AtDouble c s) :
    BlsG2Double.RISCV64.Invocation (doubleAnchor c.cpu).pc := by
  let scope := BlsG2Double.RISCV64.scopeAt s
  let cpu := view scope s
  have stack : BlsG2Double.RISCV64.stackRegion cpu = slice (stackRegion c.cpu) 656 800 :=
    show BlsG2Double.RISCV64.stackRegion s = _ from double_stack ready
  have source : (BlsG2Double.RISCV64.layout cpu).source = (layout c.cpu).first := ready.src
  have target : pointRegion (BlsG2Double.RISCV64.layout cpu).destination = doubleRegion c.cpu := by
    change pointRegion (s.reg 10) = _
    rw [ready.dst]
    rfl
  have cpuPC : cpu.pc = (doubleAnchor c.cpu).pc := ready.pc
  have pool : BlsG2Double.RISCV64.poolRegion cpu = poolRegion c.cpu := by
    change Region.mk (cpu.pc + BitVec.ofInt 64 BlsG2Double.riscvMulDelta + 34520#64) 56 = _
    rw [cpuPC]
    rfl
  have addr (which : BlsG2Double.RISCV64.Image) : which.addr cpu = (Image.child which).addr c.cpu := by
    cases which with
    | wrapper => exact cpuPC
    | multiply image =>
      cases image <;> simp [BlsG2Double.RISCV64.Image.addr,Image.addr,BlsG2Double.RISCV64.anchor,
        BlsFp2Mul.RISCV64.Image.addr,cpuPC]
    | addition image =>
      cases image <;> simp [BlsG2Double.RISCV64.Image.addr,Image.addr,BlsG2Double.RISCV64.anchor,
        BlsFp2Add.RISCV64.Image.addr,BlsFp2Add.RISCV64.calleeAddr,cpuPC]
    | subtract image =>
      cases image <;> simp [BlsG2Double.RISCV64.Image.addr,Image.addr,BlsG2Double.RISCV64.anchor,
        BlsFp2Sub.RISCV64.Image.addr,BlsFp2Sub.RISCV64.calleeAddr,cpuPC]
    | square image =>
      cases image <;> simp [BlsG2Double.RISCV64.Image.addr,Image.addr,BlsG2Double.RISCV64.anchor,
        BlsFp2Square.RISCV64.Image.addr,cpuPC]
  have extent (which : BlsG2Double.RISCV64.Image) :
      BlsG2Double.RISCV64.extent cpu which = RISCV64.extent c.cpu (.child which) := by
    unfold BlsG2Double.RISCV64.extent RISCV64.extent
    rw [addr]
    rfl
  have fitL : (pointRegion (BlsG2Double.RISCV64.layout cpu).source).Valid := by
    rw [source]
    exact c.sourceValid false
  have fitPool : (BlsG2Double.RISCV64.poolRegion cpu).Valid := by
    rw [pool]
    exact c.poolValid
  have fitS : (BlsG2Double.RISCV64.stackRegion cpu).Valid := by
    rw [stack]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2624; decide) (by decide)
  have fitD : (pointRegion (BlsG2Double.RISCV64.layout cpu).destination).Valid := by
    rw [target,double_output_slice]
    exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2624; decide) (by decide)
  have insideS (p : Addr) (h : (BlsG2Double.RISCV64.stackRegion cpu).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [stack] at h
    exact slice_inside _ _ _ c.stackValid (by change _ ≤ 2624; decide) (by decide) p h
  have insideD (p : Addr) (h : (pointRegion (BlsG2Double.RISCV64.layout cpu).destination).Contains p) :
      (stackRegion c.cpu).Contains p := by
    rw [target,double_output_slice] at h
    exact slice_inside _ _ _ c.stackValid (by change _ ≤ 2624; decide) (by decide) p h
  have perms : BlsG2Double.RISCV64.scopeAt cpu = scope := rfl
  have wS : WriteWindow (BlsG2Double.RISCV64.stackRegion cpu) s.mem := by
    rw [stack]
    exact fun off a h => ready.context.grants _ (write_slice c.writeStack 656 800 (by decide) (by change _ ≤ 2624; decide) off a h)
  have wD : WriteWindow (pointRegion (BlsG2Double.RISCV64.layout cpu).destination) s.mem := by
    rw [target,double_output_slice]
    exact fun off a h => ready.context.grants _ (write_slice c.writeStack 1456 288 (by decide) (by change _ ≤ 2624; decide) off a h)
  have placement : BlsG2Double.RISCV64.Placed cpu cpu := by
    constructor
    · intro image
      change Crypto.P256.ModAdd.RISCV64.Linked.Loaded image.bytes (image.addr cpu) (view scope s).mem
      rw [addr image]
      exact child_code (ready.places.image (.child image))
    · intro image
      change (view scope s).mem.canExec (image.addr cpu) _ = true
      rw [addr image,view_mem]
      apply (restricted_exec (scope := scope) (fun i fit => ?_)).trans (ready.places.exec (.child image))
      have hit := caller_region_contains_offset _ (c.codeValid (.child image)) i fit
      apply Or.inl
      apply Or.inl
      refine ⟨image,?_⟩
      change (BlsG2Double.RISCV64.extent cpu image).Contains _
      rw [extent image]
      exact hit
    · intro image
      rw [addr image]
      exact ready.places.even (.child image)
  refine {
    cpu := cpu, pc := ready.pc, placed := placement, permissions := restricted_scope _ _,
    sourceValid := fitL, outputValid := fitD, stackValid := fitS,
    poolValid := fitPool, codeValid := fun image => extent image ▸ c.codeValid (.child image),
    stackSource := ?_, stackOutput := ?_, stackPool := ?_, stackCode := ?_, outPool := ?_, outCode := ?_,
    aliases := ?_, readSource := ?_, readStack := ?_, readPool := ?_, writeStack := ?_, writeOutput := ?_,
    stackAligned := ?_, returnAligned := ready.linked, sourceAligned := by rw [source]; exact c.sourceAligned false,
    outputAligned := ?_, canonical := ?_, modulusMatches := ?_, inverseMatches := ?_ }
  · rw [source]
    exact fun p h => c.stackSource false p ⟨insideS p h.1,h.2⟩
  · rw [stack,target,double_output_slice]
    exact slices_disjoint _ _ _ _ _ c.stackValid (by decide) (by change _ ≤ 2624; decide) (by decide) (by decide)
  · rw [pool]
    exact fun p h => c.stackPool p ⟨insideS p h.1,h.2⟩
  · intro image p h
    exact c.stackCode (.child image) p ⟨insideS p h.1,extent image ▸ h.2⟩
  · rw [pool]
    exact fun p h => c.stackPool p ⟨insideD p h.1,h.2⟩
  · intro image p h
    exact c.stackCode (.child image) p ⟨insideD p h.1,extent image ▸ h.2⟩
  · apply Or.inr
    exact fun p h => c.stackSource false p ⟨insideD p h.1,(source ▸ h.2 : (pointRegion (layout c.cpu).first).Contains p)⟩
  · apply restrict_reads (scope := scope) fitL
    · rw [source]
      exact fun off a h => ready.context.grants _ (c.readSource false off a h)
    · intro p h
      by_cases w : (pointRegion (BlsG2Double.RISCV64.layout cpu).destination).Contains p
      · exact .inr (.inl w)
      · exact .inl (.inr (.inr ⟨h,w⟩))
  · apply restrict_reads (scope := scope) fitS _ (fun p h => .inr (.inr h))
    rw [stack]
    exact fun off a h => ready.context.grants _ (read_slice c.readStack 656 800 (by decide) (by change _ ≤ 2624; decide) off a h)
  · apply restrict_reads (scope := scope) fitPool _ (fun p h => .inl (.inr (.inl h)))
    rw [pool]
    exact fun off a h => ready.context.grants _ (c.readPool off a h)
  · exact restrict_writes (scope := scope) fitS wS (fun p h => .inr h)
  · exact restrict_writes (scope := scope) fitD wD (fun p h => .inl h)
  · change (s.reg 2).toNat % 16 = 0
    rw [ready.stack]
    exact work_alignment c
  · change (s.reg 10).toNat % 8 = 0
    rw [ready.dst,← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16),work_alignment c]
  · intro i
    unfold BlsG2Double.inputValue
    change (BlsFp6Neg.readFp2 (restrictMem scope s.mem) (s.reg 11+BitVec.ofNat 64 (96 * i.val))).canonical
    rw [BlsFp6Mul.RISCV64.view_read_coefficients,ready.src]
    exact ready.canonical i
  · rw [pool]
    change readWords (restrictMem scope s.mem) _ = _
    rw [BlsFp6Mul.RISCV64.default_view_read_words]
    exact ready.context.words
  · rw [pool]
    change (restrictMem scope s.mem).read64 _ = _
    rw [BlsFp6Mul.RISCV64.restricted_read64]
    exact ready.context.inverse

structure Doubled {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  result : pointValue out.mem (layout c.cpu).work =
    BlsG2Double.reference (readPoint s.mem (layout c.cpu).first)
  returned : out.pc = s.reg 1
  stack : out.reg 2 = (layout c.cpu).work
  saved : ∀ i : Fin 13, out.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
    s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register
  outside : ∀ p, ¬(BlsG2Double.RISCV64.stackRegion s).Contains p → ¬(doubleRegion c.cpu).Contains p →
    out.mem.cells p = s.mem.cells p

private theorem double_reanchor {start anchor before after : CPU} {trace : List (List Access)}
    (pc : start.pc = anchor.pc) (walk : BlsG2Double.RISCV64.Path start before trace after) :
    BlsG2Double.RISCV64.Path anchor before trace after := by
  induction walk with
  | nil st => exact .nil st
  | segment image head _ ih =>
    have address : image.addr start = image.addr anchor := by
      cases image with
      | wrapper => exact pc
      | multiply i =>
        cases i <;> simp [BlsG2Double.RISCV64.Image.addr,BlsG2Double.RISCV64.anchor,
          BlsFp2Mul.RISCV64.Image.addr,pc]
      | square i =>
        cases i <;> simp [BlsG2Double.RISCV64.Image.addr,BlsG2Double.RISCV64.anchor,
          BlsFp2Square.RISCV64.Image.addr,pc]
      | addition i =>
        cases i <;> simp [BlsG2Double.RISCV64.Image.addr,BlsG2Double.RISCV64.anchor,
          BlsFp2Add.RISCV64.Image.addr,BlsFp2Add.RISCV64.calleeAddr,pc]
      | subtract i =>
        cases i <;> simp [BlsG2Double.RISCV64.Image.addr,BlsG2Double.RISCV64.anchor,
          BlsFp2Sub.RISCV64.Image.addr,BlsFp2Sub.RISCV64.calleeAddr,pc]
    exact .segment image (address ▸ head) ih

theorem run_double {base : Addr} (c : Invocation base) {s : CPU} (ready : AtDouble c s) :
    ∃ out trace sealed, Path c.cpu s trace out ∧
      BlsG2Double.RISCV64.Transcript (doubleInvocation c ready) sealed trace ∧ Doubled c s out := by
  let scope := BlsG2Double.RISCV64.scopeAt s
  let child := doubleInvocation c ready
  obtain ⟨small,trace,walk,route,numerical⟩ := BlsG2Double.RISCV64.serial child
  have placed := double_reanchor (anchor := doubleAnchor c.cpu) (show child.cpu.pc = _ from ready.pc) walk
  obtain ⟨out,path,viewed,frame⟩ := restore_path (scope := scope) (lift_child placed) s rfl
  have caller := numerical.caller
  have pc := caller.pc
  have sp := caller.sp
  have regs := caller.saved
  rw [viewed] at pc sp regs
  have value := numerical.value
  change pointValue small.mem (s.reg 10) =
    BlsG2Double.reference (readPoint (restrictMem scope s.mem) (s.reg 11)) at value
  rw [viewed,view_mem] at value
  simp only [pointValue,readPoint,BlsFp6Mul.RISCV64.view_read_coefficients,ready.dst,ready.src] at value ⊢
  refine ⟨out,trace,small,path,route,⟨value,pc,sp.trans ready.stack,regs,?_⟩⟩
  intro p outsideStack outsideDouble
  apply frame p
  intro hit
  rcases hit with dst | stack
  · change (pointRegion (s.reg 10)).Contains p at dst
    rw [ready.dst] at dst
    exact outsideDouble dst
  · exact outsideStack stack

end Crypto.BlsG2Add.RISCV64
