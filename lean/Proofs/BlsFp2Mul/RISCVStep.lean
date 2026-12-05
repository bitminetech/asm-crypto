import Proofs.BlsFp2Mul.RISCVLeaf
import Proofs.BlsFp2Mul.ScalarReadiness

namespace Crypto.BlsFp2Mul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (align_link)

def executeSite (site : CallSite) (curr : CPU) : CPU :=
  runDecoded (leafCode site.operation) (actualEntry site curr)

def parentSpill (s : CPU) : Region := slice (stack s) 272 104

theorem output_field {base : Addr} (c : Invocation base) (site : CallSite) :
    (fieldRegion ((layout c.cpu).resolve site.arguments.destination)).Valid := by
  have valid := layout_valid c
  cases site
  · exact slot_valid valid 0
  · exact slot_valid valid 1
  · exact slot_valid valid 2
  · exact slot_valid valid 3
  · exact slot_valid valid 2
  · exact slot_valid valid 2
  · exact slot_valid valid 2
  · exact coeff_valid _ valid.output 0

private theorem backup_memory {base : Addr} (c : Invocation base) {curr : CPU} (site : CallSite)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (q : Addr)
    (outside : ¬ (childSpill c.cpu).Contains q) :
    (backingMemory site.operation (actualEntry site curr)).cells q = curr.mem.cells q := by
  cases op : site.operation
  case multiply =>
    have foot := mul_footprints c site op ready ptrs
    have frame : Crypto.Kzg.FrMul.RISCV64.stackRegion (actualEntry site curr) = childSpill c.cpu := by
      change (⟨Crypto.Kzg.FrMul.RISCV64.savedStack (actualEntry site curr), 80⟩ : Region) = _
      rw [leaf_stack_base site ready ptrs]
      rfl
    refine (Crypto.Kzg.FrMul.RISCV64.save_outside _ foot.stack q ?_).trans ?_
    · rwa [frame]
    · rw [ready.memory]
  case add =>
    change (actualEntry site curr).mem.cells q = _
    rw [ready.memory]
  case subtract =>
    change (actualEntry site curr).mem.cells q = _
    rw [ready.memory]

private theorem backing_slots {base : Addr} (c : Invocation base) {curr : CPU} (site : CallSite)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) :
    currentSlots (backingMemory site.operation (actualEntry site curr)) (layout c.cpu) = currentSlots curr.mem (layout c.cpu) := by
  let m := backingMemory site.operation (actualEntry site curr)
  let p := layout c.cpu
  have v : p.Valid := layout_valid c
  have slot (i : Fin 4) : fieldValue m (slotAddress p i) = fieldValue curr.mem (slotAddress p i) := by
    apply congrArg Words.value
    apply read_field_agree _ (slot_valid v i)
    intro q inSlot
    exact backup_memory c site ready ptrs q (fun hit => child_apart_slot c i q ⟨hit, inSlot⟩)
  have field : fieldValue m p.destination = fieldValue curr.mem p.destination := by
    apply congrArg Words.value
    have known : (fieldRegion p.destination).Valid := by
      have fit := c.resultValid
      change p.destination.toNat + 96 ≤ 2^64 at fit
      change p.destination.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ known
    intro q inResult
    apply backup_memory c site ready ptrs
    intro here
    apply c.stackSepResult q ⟨child_in_stack c q here, ?_⟩
    change p.destination.toNat ≤ q.toNat ∧ q.toNat < p.destination.toNat + 96
    change p.destination.toNat ≤ q.toNat ∧ q.toNat < p.destination.toNat + 48 at inResult
    exact ⟨inResult.1, by have := inResult.2; omega⟩
  change currentSlots m p = currentSlots curr.mem p
  simp only [currentSlots, slot, field]

private theorem backup_inputs {base : Addr} (c : Invocation base) {curr : CPU} (site : CallSite)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (p : Addr)
    (valid : (pairRegion p).Valid) (apart : (stack c.cpu).Disjoint (pairRegion p)) :
    coeffs (backingMemory site.operation (actualEntry site curr)) p = coeffs curr.mem p := by
  have field (i : Fin 2) :
      readWords (backingMemory site.operation (actualEntry site curr)) (coefficientAddress p i) =
        readWords curr.mem (coefficientAddress p i) := by
    apply read_field_agree _ (coeff_valid _ valid i)
    intro q inside
    exact backup_memory c site ready ptrs q (fun hit =>
      apart q ⟨child_in_stack c q hit, coeff_inside _ valid i q inside⟩)
  have low : readWords (backingMemory site.operation (actualEntry site curr)) p = readWords curr.mem p := by
    simpa [coefficientAddress] using field 0
  exact congrArg₂ Coefficients.mk low (field 1)

private theorem leaves_inputs {base : Addr} (c : Invocation base) {site : CallSite} (early : site ≠ .realDifference)
    {m out : Arm64.Memory} {word : Words}
    (w : FieldWrite m out ((layout c.cpu).resolve site.arguments.destination) word) :
    coeffs out (layout c.cpu).left = coeffs m (layout c.cpu).left ∧
      coeffs out (layout c.cpu).right = coeffs m (layout c.cpu).right := by
  have valid := layout_valid c
  cases site
  · exact inputs_kept valid 0 w
  · exact inputs_kept valid 1 w
  · exact inputs_kept valid 2 w
  · exact inputs_kept valid 3 w
  · exact inputs_kept valid 2 w
  · exact inputs_kept valid 2 w
  · exact inputs_kept valid 2 w
  · exact False.elim (early rfl)

theorem resume_even (s : CPU) (site : CallSite) (even : s.pc.toNat % 2 = 0) :
    (resumeAddr site s).toNat % 2 = 0 := by
  have small : site.riscvOffset + 4 < 2^64 := by cases site <;> decide
  have evenOff : (site.riscvOffset + 4) % 2 = 0 := by cases site <;> decide
  simp only [resumeAddr, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, even, evenOff]

def siteEvents (site : CallSite) (s : CPU) : List (List Access) :=
  siteHeadEvents site s ++ observations (leafCode site.operation) (actualEntry site s)

structure StepEffect (site : CallSite) (start curr out : CPU) : Prop where
  pointers : Pointers start out
  pc : out.pc = resumeAddr site start
  values : currentSlots out.mem (layout start) =
    (currentSlots curr.mem (layout start)).invoke (coeffs curr.mem (layout start).left)
      (coeffs curr.mem (layout start).right) site
  inputs : site ≠ .realDifference → coeffs out.mem (layout start).left = coeffs curr.mem (layout start).left ∧
    coeffs out.mem (layout start).right = coeffs curr.mem (layout start).right
  frame : ∀ p, ¬ (childSpill start).Contains p → ¬ (fieldRegion ((layout start).resolve site.arguments.destination)).Contains p →
    out.mem.cells p = curr.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
theorem run_site {base : Addr} (c : Invocation base) {curr : CPU} {past : List (List Access)}
    (path : Path c.cpu c.cpu past curr) (site : CallSite) (ptrs : Pointers c.cpu curr)
    (pc : curr.pc = c.cpu.pc + BitVec.ofNat 64 (prepareOffset site))
    (canA : fieldValue curr.mem ((layout c.cpu).resolve site.arguments.left) < modulus)
    (canB : fieldValue curr.mem ((layout c.cpu).resolve site.arguments.right) < modulus) :
    Path c.cpu curr (siteEvents site curr) (executeSite site curr) ∧ StepEffect site c.cpu curr (executeSite site curr) := by
  let entry := actualEntry site curr
  let out := executeSite site curr
  obtain ⟨head, ready⟩ := enter_site site (path.keeps_placed c.placed) pc
  have through := path.append head
  have aPtr : entry.reg 11 = (layout c.cpu).resolve site.arguments.left :=
    ready.left.trans (ptrs.resolve _)
  have bPtr : entry.reg 12 = (layout c.cpu).resolve site.arguments.right :=
    ready.right.trans (ptrs.resolve _)
  have outPtr : entry.reg 10 = (layout c.cpu).resolve site.arguments.destination :=
    ready.destination.trans (ptrs.resolve _)
  have memory : entry.mem = curr.mem := ready.memory
  obtain ⟨tail, ⟨scalar⟩, registers⟩ := run_leaf c site ptrs ready (through.keeps_placed c.placed)
    (through.keeps_permissions c.grants) (PoolReady.of_path c through) (by rwa [memory, aPtr]) (by rwa [memory, bPtr])
  have full := head.append tail
  have scalarValue : scalar.result.value = site.operation.compute
      (fieldValue curr.mem ((layout c.cpu).resolve site.arguments.left))
      (fieldValue curr.mem ((layout c.cpu).resolve site.arguments.right)) := by
    have raw := scalar.value
    rw [memory, aPtr, bPtr] at raw
    exact raw
  have destinationEq : out.mem =
      writeWords (backingMemory site.operation entry) ((layout c.cpu).resolve site.arguments.destination) scalar.result := by
    have written : out.mem = _ := scalar.memory
    rwa [outPtr] at written
  have effect : FieldWrite (backingMemory site.operation entry) out.mem
      ((layout c.cpu).resolve site.arguments.destination) scalar.result := by
    rw [destinationEq]
    exact FieldWrite.of_store _ _ _ (output_field c site)
  have link : entry.reg 1 = resumeAddr site c.cpu := ready.link
  have target : out.pc = resumeAddr site c.cpu := by
    have raw : out.pc = entry.reg 1 &&& 18446744073709551614#64 := scalar.pc
    rw [raw, link]
    exact align_link _ (resume_even _ site (c.placed.even .wrapper))
  refine ⟨full, ⟨⟨registers.out.trans (ready.outSaved.trans ptrs.output),
      registers.left.trans (ready.leftSaved.trans ptrs.left), registers.right.trans (ready.rightSaved.trans ptrs.right),
      scalar.stack.trans (ready.stack.trans ptrs.work)⟩, target, ?_, ?_, ?_⟩⟩
  · exact scalar_store (layout_valid c) site effect (backing_slots c site ready ptrs) scalarValue
  · intro early
    obtain ⟨left, right⟩ := leaves_inputs c early effect
    exact ⟨left.trans (backup_inputs c site ready ptrs _ c.leftValid c.stackSepLeft),
      right.trans (backup_inputs c site ready ptrs _ c.rightValid c.stackSepRight)⟩
  · intro q noSpill noWrite
    exact (effect.outside q noWrite).trans (backup_memory c site ready ptrs q noSpill)

end Crypto.BlsFp2Mul.RISCV64
