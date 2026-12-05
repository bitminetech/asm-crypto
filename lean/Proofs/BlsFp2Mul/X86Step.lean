import Proofs.BlsFp2Mul.X86LeafAddSub
import Proofs.BlsFp2Mul.X86LeafMul
import Proofs.BlsFp2Mul.ScalarReadiness

namespace Crypto.BlsFp2Mul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.AES128CTR.X86_64 (observations)

def executeSite (site : CallSite) (start curr : Cpu) : Cpu :=
  execute (leafCode site.operation) (actualEntry site start curr)

private theorem backup_memory {base : Val} (c : Invocation base) {curr : Cpu} (site : CallSite)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (q : Val)
    (outside : ¬ (childSpill c.cpu).Contains q) :
    (backingMemory site.operation (actualEntry site c.cpu curr)).cells q = (byteView curr.mem).cells q := by
  cases op : site.operation
  case multiply => exact (pushed_memory_frame c site ready ptrs q outside).trans (call_memory_frame c site ready ptrs q outside)
  case add => exact call_memory_frame c site ready ptrs q outside
  case subtract => exact call_memory_frame c site ready ptrs q outside

private theorem backing_slots {base : Val} (c : Invocation base) {curr : Cpu} (site : CallSite)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) :
    currentSlots (backingMemory site.operation (actualEntry site c.cpu curr)) (layout c.cpu) = currentSlots (byteView curr.mem) (layout c.cpu) := by
  let m := backingMemory site.operation (actualEntry site c.cpu curr)
  let p := layout c.cpu
  have v : p.Valid := layout_valid c
  have slot (i : Fin 4) : fieldValue m (slotAddress p i) = fieldValue (byteView curr.mem) (slotAddress p i) := by
    apply congrArg Words.value
    apply read_field_agree _ (slot_valid v i)
    intro q inSlot
    exact backup_memory c site ready ptrs q (fun hit => child_slot c i q ⟨hit, inSlot⟩)
  have field : fieldValue m p.destination = fieldValue (byteView curr.mem) p.destination := by
    apply congrArg Words.value
    have known : (fieldRegion p.destination).Valid := by
      have fit := c.outputValid
      change p.destination.toNat + 96 ≤ 2^64 at fit
      change p.destination.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree _ known
    intro q inResult
    apply backup_memory c site ready ptrs
    intro here
    apply c.stackOutput q ⟨child_contained c q here, ?_⟩
    change p.destination.toNat ≤ q.toNat ∧ q.toNat < p.destination.toNat + 96
    change p.destination.toNat ≤ q.toNat ∧ q.toNat < p.destination.toNat + 48 at inResult
    exact ⟨inResult.1, by have := inResult.2; omega⟩
  change currentSlots m p = currentSlots (byteView curr.mem) p
  simp only [currentSlots, slot, field]

private theorem backup_inputs {base : Val} (c : Invocation base) {curr : Cpu} (site : CallSite)
    (ready : CallReady site c.cpu curr) (ptrs : Pointers c.cpu curr) (p : Val)
    (valid : (pairRegion p).Valid) (apart : (stackRegion c.cpu).Disjoint (pairRegion p)) :
    coeffs (backingMemory site.operation (actualEntry site c.cpu curr)) p = coeffs (byteView curr.mem) p := by
  have field (i : Fin 2) :
      readWords (backingMemory site.operation (actualEntry site c.cpu curr)) (coefficientAddress p i) =
        readWords (byteView curr.mem) (coefficientAddress p i) := by
    apply read_field_agree _ (coeff_valid _ valid i)
    intro q inside
    exact backup_memory c site ready ptrs q (fun hit =>
      apart q ⟨child_contained c q hit, coeff_inside _ valid i q inside⟩)
  have low : readWords (backingMemory site.operation (actualEntry site c.cpu curr)) p = readWords (byteView curr.mem) p := by
    simpa [coefficientAddress] using field 0
  exact congrArg₂ Coefficients.mk low (field 1)

private theorem leaves_inputs {base : Val} (c : Invocation base) {site : CallSite} (early : site ≠ .realDifference)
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

private theorem run_leaf {base : Val} (c : Invocation base) {curr : Cpu} (site : CallSite)
    (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr)
    (placed : Placed c.cpu (actualEntry site c.cpu curr) c.authority) (pool : PoolReady c.cpu (actualEntry site c.cpu curr))
    (left : (memoryWords (actualEntry site c.cpu curr) (srcA (actualEntry site c.cpu curr))).value < modulus)
    (right : (memoryWords (actualEntry site c.cpu curr) (srcB (actualEntry site c.cpu curr))).value < modulus) :
    let entry := actualEntry site c.cpu curr
    let out := executeSite site c.cpu curr
    ∃ events, Path c.cpu c.authority entry events out ∧
      Nonempty (ScalarResult site.operation entry out) ∧ CapturedRegisters entry out ∧ LeafObservation site.operation c.cpu c.authority entry events := by
  unfold executeSite
  cases op : site.operation
  · exact run_multiply c site op ptrs ready placed pool right
  · exact run_add c site op ptrs ready placed pool left right
  · exact run_subtract c site op ptrs ready placed pool left right

def siteHead (site : CallSite) (curr : Cpu) : List Event :=
  observations (operationArgs site) curr ++ [callEvent site (actualArgs site curr)]

def SiteObservation (site : CallSite) (start curr : Cpu) (authority : Authority) (events : List Event) : Prop :=
  ∃ tail, LeafObservation site.operation start authority (actualEntry site start curr) tail ∧
    events = siteHead site curr ++ tail

structure StepEffect (site : CallSite) (start curr out : Cpu) : Prop where
  pointers : Pointers start out
  pc : out.rip = x86Resume site start.rip
  live : out.ms = none
  values : currentSlots (byteView out.mem) (layout start) =
    (currentSlots (byteView curr.mem) (layout start)).invoke (coeffs (byteView curr.mem) (layout start).left)
      (coeffs (byteView curr.mem) (layout start).right) site
  inputs : site ≠ .realDifference → coeffs (byteView out.mem) (layout start).left = coeffs (byteView curr.mem) (layout start).left ∧
    coeffs (byteView out.mem) (layout start).right = coeffs (byteView curr.mem) (layout start).right
  frame : ∀ p, ¬ (childSpill start).Contains p → ¬ (fieldRegion ((layout start).resolve site.arguments.destination)).Contains p →
    (byteView out.mem).cells p = (byteView curr.mem).cells p

attribute [local irreducible] execute actualArgs actualEntry byteView memoryWords

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4200000 in
theorem run_site {base : Val} (c : Invocation base) {curr : Cpu} {past : List Event}
    (path : Path c.cpu c.authority c.cpu past curr) (site : CallSite) (ptrs : Pointers c.cpu curr)
    (pc : curr.rip = c.cpu.rip + BitVec.ofNat 64 (CallSite.prepareOffset site)) (live : curr.ms = none)
    (canA : fieldValue (byteView curr.mem) ((layout c.cpu).resolve site.arguments.left) < modulus)
    (canB : fieldValue (byteView curr.mem) ((layout c.cpu).resolve site.arguments.right) < modulus) :
    ∃ events, Path c.cpu c.authority curr events (executeSite site c.cpu curr) ∧
      StepEffect site c.cpu curr (executeSite site c.cpu curr) ∧ SiteObservation site c.cpu curr c.authority events := by
  let entry := actualEntry site c.cpu curr
  let out := executeSite site c.cpu curr
  have stack (i : Nat) (fits : i < 8) :
      canonical (curr.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) = true ∧
      c.authority.writable (curr.regs.get .rsp - 8#64 + BitVec.ofNat 64 i) := by
    rw [ptrs.work, nested_offset]
    exact nested_write c i fits
  obtain ⟨head, ready⟩ := enter_prepared site (path.keeps_placed c.placed) pc live (c.calleeCanonical site) stack
  have through := path.append head
  have aPtr := ready.left.trans (ptrs.resolve site.arguments.left)
  have bPtr := ready.right.trans (ptrs.resolve site.arguments.right)
  have outPtr := ready.destination.trans (ptrs.resolve site.arguments.destination)
  have inputs := operand_fields c site
  have separate := child_apart_operands c site
  have aWords : memoryWords entry (srcA entry) =
      readWords (byteView curr.mem) ((layout c.cpu).resolve site.arguments.left) := by
    simp only [words_view, srcA]
    rw [aPtr]
    apply read_field_agree _ inputs.1
    intro p h
    exact call_memory_frame c site ready ptrs p (fun write => separate.1 p ⟨write, h⟩)
  have bWords : memoryWords entry (srcB entry) =
      readWords (byteView curr.mem) ((layout c.cpu).resolve site.arguments.right) := by
    simp only [words_view, srcB]
    rw [bPtr]
    apply read_field_agree _ inputs.2
    intro p h
    exact call_memory_frame c site ready ptrs p (fun write => separate.2 p ⟨write, h⟩)
  obtain ⟨_, tail, ⟨scalar⟩, registers, observation⟩ := run_leaf c site ptrs ready (through.keeps_placed c.placed)
    (PoolReady.of_path c through) (by rwa [aWords]) (by rwa [bWords])
  have scalarValue : scalar.words.value = site.operation.compute
      (fieldValue (byteView curr.mem) ((layout c.cpu).resolve site.arguments.left))
      (fieldValue (byteView curr.mem) ((layout c.cpu).resolve site.arguments.right)) := by
    have raw := scalar.value
    change scalar.words.value = site.operation.compute (memoryWords entry (srcA entry)).value
      (memoryWords entry (srcB entry)).value at raw
    rw [aWords, bWords] at raw
    exact raw
  have effect : FieldWrite (backingMemory site.operation entry) (byteView out.mem)
      ((layout c.cpu).resolve site.arguments.destination) scalar.words := by
    have stored : FieldWrite (backingMemory site.operation entry) (byteView out.mem) (entry.regs.get .rdi) scalar.words := scalar.effect
    rwa [outPtr] at stored
  have target : out.rip = x86Resume site c.cpu.rip := scalar.returns.trans ready.link
  have stackRestored : out.regs.get .rsp = (layout c.cpu).work := by
    rw [show out.regs.get .rsp = entry.regs.get .rsp + 8#64 from scalar.stack, ready.stack, BitVec.sub_add_cancel]
    exact ptrs.work
  refine ⟨_, head.append tail, ⟨⟨registers.out.trans (ready.outSaved.trans ptrs.output),
      registers.left.trans (ready.leftSaved.trans ptrs.left), registers.right.trans (ready.rightSaved.trans ptrs.right),
      stackRestored⟩, target, scalar.live, ?_, ?_, ?_⟩, ⟨_, observation, rfl⟩⟩
  · exact scalar_store (layout_valid c) site effect (backing_slots c site ready ptrs) scalarValue
  · intro early
    obtain ⟨left, right⟩ := leaves_inputs c early effect
    exact ⟨left.trans (backup_inputs c site ready ptrs _ c.leftValid c.stackLeft),
      right.trans (backup_inputs c site ready ptrs _ c.rightValid c.stackRight)⟩
  · intro q noSpill noWrite
    exact (effect.outside q noWrite).trans (backup_memory c site ready ptrs q noSpill)

end Crypto.BlsFp2Mul.X86_64
