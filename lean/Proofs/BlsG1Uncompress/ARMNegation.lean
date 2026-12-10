import Proofs.BlsG1Uncompress.ARMCompareSign
import Proofs.BlsG1Uncompress.ARMNegCopyPath
import Proofs.BlsFpNeg.ARM64StandardActualTrace
import Proofs.BlsFp2Square.ARMLeaf

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.BlsFpNeg (FieldElement Words modulus)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted)
open EthLib.Base.ByteOrder (toLE toLE_ofLE)


private theorem actual_words (m : Arm64.Memory) (p : Address) :
    Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords m p = Crypto.BlsFpNeg.ARM64.readWords m p := by
  simp [Crypto.BlsFpNeg.ARM64.Standard.Actual.readWords, Crypto.BlsFpNeg.ARM64.readWords]

private theorem actual_write (m : Arm64.Memory) (p : Address) (w : Words) :
    Crypto.BlsFpNeg.ARM64.Standard.Actual.writeWords m p w = Crypto.BlsFpNeg.ARM64.writeWords m p w := by
  congr 1

private theorem word_fits (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by
  have bound := i.isLt
  omega

theorem neg_registers {base : Address} {origin s : State}
    (cur : Cursor base origin s CallSite.negate.start) :
    (entered .negate s).readReg64 .x0 = (rhsArea origin).base ∧
    (entered .negate s).readReg64 .x1 = (yArea origin).base := by
  have setup := entered_effect .negate base s cur.pc
  have arg : s.sp + 48#64 = (yArea origin).base := by rw [cur.stack, y_base]
  have src : s.sp + 144#64 = (rhsArea origin).base := by rw [cur.stack, rhs_base]
  exact ⟨setup.first.trans src, setup.second.trans arg⟩

theorem neg_operands {base : Address} (c : Invocation base) {e : State}
    (pc : e.pc = negAt base) (src : e.readReg64 .x0 = (rhsArea c.cpu).base)
    (dst : e.readReg64 .x1 = (yArea c.cpu).base) (ctx : Context base c.cpu e) :
    Crypto.BlsFpNeg.ARM64.Standard.Actual.Operands
      (runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves e) := by
  obtain ⟨r0, r1, lr, mem, sp, live, epc⟩ := Crypto.BlsFpNeg.ARM64.Standard.prefix_effect e
  have constants : Crypto.BlsFpNeg.ARM64.Standard.Actual.constantAddr
      (runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves e) = (literalArea base .negModulus).base := by
    simp [Crypto.BlsFpNeg.ARM64.Standard.Actual.constantAddr, Crypto.BlsFpNeg.ARM64.Standard.arm64ModulusOffset,
      Crypto.BlsFpNeg.StandardImage.arm64ModulusOffset, epc, pc, literalArea,
      Crypto.BlsFpNeg.ARM64.Standard.Actual.modulusRegion, BitVec.add_assoc]
  have readable (p : Address) (held : (rhsArea c.cpu).Contains p) : e.mem.canRead p 1 = true :=
    ctx.read p (c.readFrame p (local_inside c 1280 48 (by decide) held))
  have writable (p : Address) (held : (yArea c.cpu).Contains p) : e.mem.canWrite p 1 = true :=
    ctx.write p (c.writeFrame p (local_inside c 1184 48 (by decide) held))
  constructor
  · intro i
    rw [mem, r1, src]
    exact caller_region_read _ _ (local_valid c 1280 48 (by decide)) readable _ _ (word_fits i)
  · intro i
    rw [mem, constants]
    exact caller_region_read _ _ (c.validLiteral .negModulus)
      (fun p held => ctx.read p (c.readLiteral .negModulus p held)) _ _ (word_fits i)
  · rw [mem, constants, actual_words, ctx.literal_words c .negModulus (Nat.le_refl 48)]
    exact c.constants.directModulus .negModulus (by simp)
  · intro i
    rw [mem, r0, dst]
    exact caller_region_write _ _ (local_valid c 1184 48 (by decide)) writable _ _ (word_fits i)

structure Negated (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 0x19c
  yBytes : (Crypto.BlsFpNeg.ARM64.readWords out.mem (yArea origin).base).bytes =
    toLE 48 (BlsFpNeg.reference (Crypto.BlsFpNeg.ARM64.readWords before.mem (rhsArea origin).base).bytes)
  frame : ∀ p, ¬(yArea origin).Contains p → out.mem.cells p = before.mem.cells p

attribute [local irreducible] runDecoded Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4000000 in
theorem negate_y_replay {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.negate.start) (ctx : Context base c.cpu s)
    (canonical : (Crypto.BlsFpNeg.ARM64.readWords s.mem (rhsArea c.cpu).base).value < modulus) :
    ∃ out events, LinkedExecution (imageAt base) s (invokeEvents .negate s ++ events) out ∧
      Crypto.Poly1305.ARM64.Replay (Crypto.BlsFpNeg.ARM64.Standard.Actual.image (negAt base)) (entered .negate s)
        Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode events out ∧ Negated base c.cpu s out := by
  let e := entered .negate s
  have transfer := entered_effect .negate base s cur.pc
  obtain ⟨src, dst⟩ := neg_registers cur
  have call := invoke_segment .negate cur.pc (ctx.loaded .wrapper) cur.live
  have same (p : Address) : e.mem.cells p = s.mem.cells p :=
    congrArg (fun m : Arm64.Memory => m.cells p) transfer.memory
  have inner := ctx.advance call (fun p _ => same p) (fun p _ => same p)
  have atEntry : e.pc = negAt base := transfer.pc
  have ready := neg_operands c atEntry src dst inner
  have check : (Crypto.BlsFpNeg.ARM64.readWords e.mem (e.readReg64 .x0)).value < modulus := by
    rw [src, transfer.memory]
    exact canonical
  have live := transfer.live.trans cur.live
  obtain ⟨bodyEvents, body⟩ := Crypto.BlsFpNeg.ARM64.Standard.Actual.native_trace atEntry live (inner.loaded .negate) ready check
  obtain ⟨memory, pc, stack, running, status, value⟩ := Crypto.BlsFpNeg.ARM64.Standard.Actual.entry_serial e ready check
  rw [actual_words, BlsFpNeg.ethlib_agreement _ (by rw [BlsFpNeg.ofLE_words]; exact check)] at value
  rw [actual_words, actual_write] at memory
  let out := runDecoded Crypto.BlsFpNeg.ARM64.Standard.Actual.fullCode e
  let words := BlsFpNeg.negateWords (Crypto.BlsFpNeg.ARM64.readWords e.mem (e.readReg64 .x0))
  have extent : (fieldRegion (e.readReg64 .x1)).Valid := by
    change (⟨e.readReg64 .x1, 48⟩ : Region).Valid
    rw [dst]
    exact local_valid c 1184 48 (by decide)
  have stored : FieldWrite e.mem out.mem (e.readReg64 .x1) words := by
    change out.mem = _ at memory
    rw [memory]
    exact FieldWrite.of_store _ _ _ extent
  have native := replay_linked (imageAt := imageAt base) (routine := Image.negate) body
    (checkStraightLine_permitted Crypto.BlsFpNeg.ARM64.Standard.Actual.image_decodes)
  have registers := Crypto.BlsFpNeg.ARM64.Standard.Actual.frame e
  refine ⟨out, bodyEvents, call.append native, body, ⟨⟨pc.trans transfer.link, stack.trans (transfer.stack.trans cur.stack),
    (registers.regs 19 (by decide)).trans (transfer.input.trans cur.inputPointer),
    (registers.regs 20 (by decide)).trans (transfer.output.trans cur.outputPointer),
    (registers.regs 21 (by decide)).trans (transfer.header.trans cur.header), running.trans live⟩, ?_, ?_⟩⟩
  · have result := stored.result
    rw [dst] at result
    rw [result]
    have numeric : EthLib.Base.ByteOrder.ofLE words.bytes =
        BlsFpNeg.reference (Crypto.BlsFpNeg.ARM64.readWords e.mem (e.readReg64 .x0)).bytes := by
      rw [BlsFpNeg.ofLE_words]
      exact value
    rw [src, transfer.memory] at numeric
    rw [← numeric, toLE_ofLE]
  · intro p away
    exact (stored.outside p (by
      change ¬(⟨e.readReg64 .x1, 48⟩ : Region).Contains p
      rw [dst]
      exact away)).trans (same p)

theorem negate_y {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s CallSite.negate.start) (ctx : Context base c.cpu s)
    (canonical : (Crypto.BlsFpNeg.ARM64.readWords s.mem (rhsArea c.cpu).base).value < modulus) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ Negated base c.cpu s out := by
  obtain ⟨out, events, run, _, result⟩ := negate_y_replay c cur ctx canonical
  exact ⟨out, _, run, result⟩

end Crypto.BlsG1Uncompress.ARM64
