import Proofs.Ed25519PointAdd.ARM64Result
import Proofs.BlsFp12Mul.ARMBorrowView

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped view_mem view_pc view_live view_sp view_reg
  code_view restrict_byte_read restrict_byte_write restore_linked_path)
open Crypto.Ed25519.PointEncode (fields WellFormed)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restrictPerm restricted_read8)

set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

theorem viewInputRegion (sc : BorrowScope) (s : State) :
    inputRegion (view sc s) = inputRegion s := by simp [inputRegion]

theorem viewRightRegion (sc : BorrowScope) (s : State) :
    rightRegion (view sc s) = rightRegion s := by simp [rightRegion]

theorem viewOutputRegion (sc : BorrowScope) (s : State) :
    outputRegion (view sc s) = outputRegion s := by simp [outputRegion]

theorem viewStackRegion (sc : BorrowScope) (s : State) :
    stackRegion (view sc s) = stackRegion s := rfl

theorem viewShared (base : Word) (sc : BorrowScope) (s : State) :
    shared base (view sc s) = shared base s := by
  funext p
  simp only [shared, viewInputRegion, viewRightRegion]

theorem viewBorrow (base : Word) (sc : BorrowScope) (s : State) :
    borrow base (view sc s) = borrow base s := by simp only [borrow, viewShared, viewStackRegion, viewOutputRegion]

theorem viewPoint (sc : BorrowScope) (s : State) (p : Word) :
    pointAt (view sc s) p = pointAt s p := by
  apply Vector.ext
  intro j hj
  simp only [pointAt, Vector.getElem_ofFn, view_mem, restricted_read8]

theorem wrapperCode (base : Word) : (program base).base = base ∧
    (program base).code.length = (wrapperRegion base).bytes := by
  exact ⟨rfl, by
    change (instructions.foldl (· ++ ·) #[]).size = 552
    decide +kernel⟩

theorem childrenCode (base : Word) (op : Operation) : (childImage base op).base = (childRegion base op).base ∧
    (childImage base op).code.length = (childRegion base op).bytes := by
  cases op
  · exact ⟨rfl, by
      change (Crypto.Ed25519.FeMul.ARM64.instructions.foldl (· ++ ·) #[]).size = 608
      decide +kernel⟩
  · exact ⟨rfl, by
      change (Crypto.Ed25519.Add.ARM64.instructions.foldl (· ++ ·) #[]).size = 84
      decide +kernel⟩
  · exact ⟨rfl, by
      change (Crypto.Ed25519.Sub.ARM64.instructions.foldl (· ++ ·) #[]).size = 84
      decide +kernel⟩

noncomputable def Invocation.clipped {base : Word} (c : Invocation base) : Invocation base := by
  let sc := borrow base c.cpu
  refine {
    cpu := view sc c.cpu
    entry := c.entry
    live := c.live
    text := code_view c.text ?_
    child := fun op => code_view (c.child op) ?_
    wrapperFits := c.wrapperFits
    codeAligned := c.codeAligned
    childFits := c.childFits
    inputFits := (viewInputRegion sc c.cpu).symm ▸ c.inputFits
    rightFits := (viewRightRegion sc c.cpu).symm ▸ c.rightFits
    coefficientFits := c.coefficientFits
    outputFits := (viewOutputRegion sc c.cpu).symm ▸ c.outputFits
    stackFits := c.stackFits
    inputAligned := (viewInputRegion sc c.cpu).symm ▸ c.inputAligned
    rightAligned := (viewRightRegion sc c.cpu).symm ▸ c.rightAligned
    outputAligned := (viewOutputRegion sc c.cpu).symm ▸ c.outputAligned
    stackAligned := c.stackAligned
    returnAligned := by simpa only [view_reg] using c.returnAligned
    inputValid := by simpa only [viewInputRegion, viewPoint] using c.inputValid
    rightValid := by simpa only [viewRightRegion, viewPoint] using c.rightValid
    coefficientLoaded := by simpa only [view_mem, restricted_read8] using c.coefficientLoaded
    coefficientRead := fun p hp => restrict_byte_read (.inl (.inr (.inr (.inr (.inr hp)))))
       (c.coefficientRead p hp)
    rightRead := fun p hp => restrict_byte_read (.inl (.inr (.inr (.inr (.inl ((viewRightRegion sc c.cpu) ▸ hp))))))
       (c.rightRead p ((viewRightRegion sc c.cpu) ▸ hp))
    inputRead := fun p hp => restrict_byte_read (.inl (.inr (.inr (.inl ((viewInputRegion sc c.cpu) ▸ hp)))))
      (c.inputRead p ((viewInputRegion sc c.cpu) ▸ hp))
    stackRead := fun p hp => restrict_byte_read (.inr (.inl hp)) (c.stackRead p hp)
    stackWrite := fun p hp => restrict_byte_write (.inl hp) (c.stackWrite p hp)
    outputWrite := fun p hp => restrict_byte_write (.inr ((viewOutputRegion sc c.cpu) ▸ hp))
      (c.outputWrite p ((viewOutputRegion sc c.cpu) ▸ hp))
    stackShared := by simpa only [viewShared] using c.stackShared
    outputShared := by simpa only [viewOutputRegion, viewShared] using c.outputShared
    stackOutput := by simpa only [viewStackRegion, viewOutputRegion] using c.stackOutput }
  · intro i hi
    exact .inl (.inl (by
      rw [(wrapperCode base).1]
      exact caller_region_contains_offset _ c.wrapperFits i ((wrapperCode base).2 ▸ hi)))
  · intro i hi
    exact .inl (.inr (.inl ⟨op, by
      rw [(childrenCode base op).1]
      exact caller_region_contains_offset _ (c.childFits op) i ((childrenCode base op).2 ▸ hi)⟩))

theorem proportion {s : State} (sc : BorrowScope) : CPUProjection (view sc s) = CPUProjection s := by
  cases s
  rfl

theorem actual_serial {base : Word} (c : Invocation base)
    (env : BorrowEnvironment (borrow base c.cpu) (fun _ => True)) :
    ∃ small serial out events, LinkedSchedule (image base) env 0 c.cpu events out ∧
      events.length ≤ 1695 ∧ SerialResult c.clipped small ∧
      small = view (borrow base c.cpu) serial ∧
      CPUProjection serial = CPUProjection out ∧
      SameCellsOn (borrow base c.cpu).protected serial.mem out.mem ∧
      (∀ p, ¬(borrow base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p) ∧
      ∀ e ∈ events, CallAccess (borrow base c.cpu) (observedAccessEvent e) := by
  obtain ⟨small, events, run, count, value⟩ := serial_addition c.clipped
  have grants : Crypto.HMACSHA256.ARM64.ScopedPermissions (borrow base c.cpu) c.clipped.cpu.mem :=
    view_scoped _ _
  have owned := run.borrowed_accesses grants
  obtain ⟨serial, path, final, outside⟩ := restore_linked_path run c.cpu rfl
  obtain ⟨out, scheduled, registers, cells⟩ :=
    path.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨small, serial, out, events, scheduled, count, value, final, registers, cells, outside, owned⟩

#print axioms actual_serial

end Crypto.Ed25519.PointAdd.ARM64
