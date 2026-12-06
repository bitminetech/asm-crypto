import Proofs.BlsG2Add.RISCVMul
import Proofs.BlsFp2Square.RISCVEqual
import Proofs.BlsG2Double.Curve

set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.BlsG2Double.RISCV64 (child_code)
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.Baseline (Region BorrowScope)
open Crypto.BlsFp6Neg (fp2Region readFp2)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsG2Double (square_reference)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem restricted_read64 restricted_exec
  view_read_coefficients default_view_read_words restrict_reads restrict_writes restricted_scope view_register)

private theorem square_text {start s : CPU} (rip : s.pc = (anchor start .square).pc)
    (j : BlsFp2Square.RISCV64.Image) :
    BlsFp2Square.RISCV64.extent s j = extent start (.child (.square j)) := by
  cases j <;> simp only [BlsFp2Square.RISCV64.extent, extent, Image.addr, Image.bytes,BlsG2Double.RISCV64.Image.addr,BlsG2Double.RISCV64.Image.bytes,child_location,
    BlsFp2Square.RISCV64.Image.addr, rip]

private theorem square_stack {start curr : CPU} (sp : curr.reg 2#5 = (layout start).work) :
    BlsFp2Square.RISCV64.stack curr = (layout start).spill := by
  change (⟨curr.reg 2#5 - 384#64, 384⟩ : Region) = ⟨start.reg 2#5 - 1552#64, 384⟩
  rw [sp]
  congr 1
  change start.reg 2#5 - 1168#64 - 384#64 = _
  bv_omega

noncomputable def nested_square_inputs {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (ctx : Context c.cpu s) (i : Fin 11) (a : Operand)
    (go : Located c.cpu s ⟨.mul, i, a, a⟩)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) :
    BlsFp2Square.RISCV64.Invocation (anchor c.cpu .square).pc := by
  let sc := BlsFp2Square.RISCV64.parameters s
  let cpu := view sc s
  have pc : s.pc = (anchor c.cpu .square).pc := by simpa only [Stage.callee, if_pos rfl] using go.pc
  have ri : ∀ j, BlsFp2Square.RISCV64.extent cpu j = extent c.cpu (.child (.square j)) := square_text pc
  have sameScope : BlsFp2Square.RISCV64.parameters cpu = sc := rfl
  have ru : BlsFp2Square.RISCV64.destination cpu = workSlot (layout c.cpu) i := by
    change fp2Region (s.reg 10#5) = _
    have dst : s.reg 10#5 = (workSlot (layout c.cpu) i).base := go.output
    rw [dst]
    exact operand_pair (layout c.cpu) (.temporary i)
  have ra : BlsFp2Square.RISCV64.input cpu = operandRegion (layout c.cpu) a := by
    change fp2Region (s.reg 11#5) = _
    have src : s.reg 11#5 = (operandRegion (layout c.cpu) a).base := go.first
    rw [src]
    exact operand_pair _ _
  have rs : BlsFp2Square.RISCV64.stack cpu = (layout c.cpu).spill := square_stack go.stack
  have rt : BlsFp2Square.RISCV64.constants cpu = constants c.cpu := by
    change (⟨s.pc + 34328#64, 56⟩ : Region) = _
    rw [pc]
    simp only [anchor, delta, constants, doubleAnchor,BlsG2Double.RISCV64.constants,BitVec.add_assoc]
    have offset : BitVec.ofInt 64 riscvSquareDelta + 34328#64 =
        BitVec.ofInt 64 riscvMulDelta + 34520#64 := by decide +kernel
    rw [offset]
    congr 1
  have sValid := child_valid c
  have lValid := operand_valid c a
  have dValid := operand_valid c (.temporary i)
  have aHeld {p : Addr}
      (h : (BlsFp2Square.RISCV64.input cpu).Contains p) :
      sc.protected p := by
    rw [← sameScope]
    by_cases w : (BlsFp2Square.RISCV64.destination cpu).Contains p
    · exact .inr (.inl w)
    · exact .inl (.inr (.inr ⟨h, w⟩))
  have addr (j : BlsFp2Square.RISCV64.Image) : j.addr cpu = (Image.child (.square j)).addr c.cpu :=
    congrArg Region.base (ri j)
  have childPlaced : BlsFp2Square.RISCV64.Placed cpu cpu := by
    refine ⟨?_, ?_, ?_⟩
    · intro j
      rw [addr]
      exact child_code (placed.image (.child (.square j)))
    · intro j
      rw [addr]
      exact (restricted_exec (scope := sc) (fun i hi => by
        rw [← sameScope]
        exact .inl (.inl ⟨j, ri j ▸ caller_region_contains_offset _ (c.codeValid (.child (.square j))) _ hi⟩))).trans
          (placed.exec (.child (.square j)))
    · intro j; rw [addr]; exact placed.even (.child (.square j))
  have localRStack : ReadWindow (layout c.cpu).spill s.mem :=
    fun o a f => ctx.grants _ ((entry_windows c).spillRead o a f)
  have localWStack : WriteWindow (layout c.cpu).spill s.mem :=
    fun o a f => ctx.grants _ ((entry_windows c).spillWrite o a f)
  refine {
    cpu := cpu
    pc := pc
    placed := childPlaced
    grants := ?_
    authority := sameScope.symm ▸ restricted_scope sc s.mem
    codeValid := fun j => (ri j).symm ▸ c.codeValid (.child (.square j))
    constantValid := rt.symm ▸ c.poolValid
    inputValid := ra.symm ▸ lValid
    resultValid := ru.symm ▸ dValid
    stackValid := rs.symm ▸ sValid
    stackSepCode := ?_
    stackSepPool := ?_
    stackSepInput := by rw [rs, ra]; exact child_operand c a
    stackSepResult := by rw [rs, ru]; exact child_operand c (.temporary i)
    resultSepCode := ?_
    resultSepPool := ?_
    inputAlias := by rw [ru, ra]; exact operand_alias c i a
    inputCanonical := ?_
    alignedStack := ?_
    alignedReturn := go.link
    alignedResult := by rw [ru]; exact operand_aligned c (.temporary i)
    alignedInput := by rw [ra]; exact operand_aligned c a
    modulusValue := ?_
    negInverseValue := ?_
  }
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact restrict_reads (ra.symm ▸ lValid) (ra.symm ▸ operand_read c ctx a) (fun _ h => aHeld h)
    · apply restrict_reads (rt.symm ▸ c.poolValid)
      · rw [rt]
        exact fun o h e => ctx.grants _ (c.readPool o h e)
      · intro p h; rw [← sameScope]; exact .inl (.inr (.inl h))
    · apply restrict_writes (ru.symm ▸ dValid) (ru.symm ▸ operand_write c ctx i)
      intro p h; rw [← sameScope]; exact .inl h
    · apply restrict_reads (rs.symm ▸ sValid) (rs.symm ▸ localRStack)
      intro p h; rw [← sameScope]; exact .inr (.inr h)
    · apply restrict_writes (rs.symm ▸ sValid) (rs.symm ▸ localWStack)
      intro p h; rw [← sameScope]; exact .inr h
  · intro j; rw [rs, ri]
    exact fun p h => c.stackCode (.child (.square j)) p ⟨spill_inside c p h.1, h.2⟩
  · rw [rs, rt]
    exact fun p h => c.stackPool p ⟨spill_inside c p h.1, h.2⟩
  · intro j; rw [ru, ri]
    exact fun p h => c.stackCode (.child (.square j)) p
      ⟨work_inside c p (workSlot_inside (layout_valid c) i p h.1), h.2⟩
  · rw [ru, rt]
    exact fun p h => c.stackPool p
      ⟨work_inside c p (workSlot_inside (layout_valid c) i p h.1), h.2⟩
  · rw [ra]
    change (readFp2 (restrictMem sc s.mem) ((operandRegion (layout c.cpu) a).base)).canonical
    rw [view_read_coefficients]
    exact aCan
  · change (s.reg 2#5).toNat % 16 = 0
    rw [go.stack]
    exact wrapper_stack_aligned c
  · rw [rt]
    change BlsFpNeg.ARM64.readWords (restrictMem sc s.mem) (constants c.cpu).base = _
    rw [default_view_read_words]
    exact ctx.words
  · rw [rt, view_mem, restricted_read64]
    exact ctx.inverse

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem square_execution {base : Addr} (c : Invocation base) {s : CPU} (placed : Placed c.cpu s)
    (ctx : Context c.cpu s) (i : Fin 11) (a : Operand) (go : Located c.cpu s ⟨.mul, i, a, a⟩)
    (aCan : reduced (operandValue (layout c.cpu) s.mem a)) :
    ∃ out events, Path c.cpu s events out ∧ StageEffect (layout c.cpu) ⟨.mul, i, a, a⟩ s.mem out.mem ∧
      out.pc = s.reg 1#5 ∧ out.reg 2#5 = (layout c.cpu).work ∧
      (∀ k : Fin 13, out.reg (frameSlot k.val).register = s.reg (frameSlot k.val).register) ∧
      (out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5) ∧
      events = BlsFp2Square.RISCV64.trace (view (BlsFp2Square.RISCV64.parameters s) s) := by
  let scope := BlsFp2Square.RISCV64.parameters s
  let inner := nested_square_inputs c placed ctx i a go aCan
  obtain ⟨native, result⟩ := BlsFp2Square.RISCV64.full_execution inner
  have serialPath := lift_child (BlsG2Double.RISCV64.lift_square (inner.pc.trans (child_location c.cpu .square).symm) native)
  obtain ⟨out, path, agrees, unchanged⟩ := restore_path (scope := scope) serialPath s rfl
  let events := BlsFp2Square.RISCV64.trace inner.cpu
  have regs (r : Reg) :
      (BlsFp2Square.RISCV64.complete inner.cpu).reg r = out.reg r :=
    (congrArg (fun x : CPU => x.reg r) agrees).trans (view_register _ _ _)
  have returned : out.pc = s.reg 1#5 :=
    (congrArg CPU.pc agrees).symm.trans result.returns
  have outSp : out.reg 2#5 = (layout c.cpu).work := (regs _).symm.trans (result.stack.trans go.stack)
  refine ⟨out, events, path, ⟨?_, ?_⟩, returned, outSp,
    fun k => (regs _).symm.trans (result.saved k),
    ⟨(regs _).symm.trans result.platform.1, (regs _).symm.trans result.platform.2⟩, rfl⟩
  · have numeric := result.value
    change (readFp2 (BlsFp2Square.RISCV64.complete inner.cpu).mem (s.reg 10#5)).values =
      BlsFp2Square.reference (readFp2 (restrictMem scope s.mem) (s.reg 11#5)).bytes at numeric
    rw [congrArg CPU.mem agrees, view_mem, view_read_coefficients, view_read_coefficients,
      go.output, go.first, ← square_reference] at numeric
    simpa only [operandValue, Crypto.BlsG2Double.bytes_value] using numeric
  · intro p avoidStack avoidOutput
    apply unchanged p
    intro h
    rcases h with outHit | stackHit
    · apply avoidOutput
      change (fp2Region (s.reg 10#5)).Contains p at outHit
      have addr : s.reg 10#5 = (workSlot (layout c.cpu) i).base := go.output
      rw [addr] at outHit
      exact outHit
    · apply avoidStack
      exact square_stack go.stack ▸ stackHit

end Crypto.BlsG2Add.RISCV64
