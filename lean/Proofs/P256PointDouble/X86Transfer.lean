import Proofs.P256PointDouble.X86FieldCalls
import Proofs.P256PointDouble.Schedule
import Proofs.P256PointLoad.WordMemory
import Proofs.P256ModMul.X86Invocation

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.P256.ModAdd (Words addLimbs subLimbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs)
open Crypto.P256.PointLoad (kept_limbs read_written_limbs read_limbs_on)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldRead fieldRun fieldMemory fieldCode mul_inputs)
open Crypto.P256.ModMul.X86_64 (scratchRegion linkRegion pushed_byte)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.HMACSHA256.X86_64 (pushedMemory)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def slotRegion (s : Cpu) (i : Slot) : Region := ⟨argumentAddress s i, 32⟩

def values (s : Cpu) (i : Slot) : Nat := (readLimbs (byteView s.mem) (argumentAddress s i)).value

structure SlotGeometry (s : Cpu) : Prop where
  valid : ∀ i : Slot, (slotRegion s i).Valid
  disjoint : ∀ i j : Slot, i ≠ j → (slotRegion s i).Disjoint (slotRegion s j)

structure ChildStack (i : CallIndex) (s : Cpu) : Prop where
  returnValid : (linkRegion (entered i s)).Valid
  returnSeparate : ∀ j : Slot, (linkRegion (entered i s)).Disjoint (slotRegion s j)
  savedValid : (operation i).kind = .mul → (scratchRegion (entered i s)).Valid
  savedSeparate : (operation i).kind = .mul → ∀ j : Slot,
    (scratchRegion (entered i s)).Disjoint (slotRegion s j)

theorem keeps_coefficient (kind : FieldOp) (s : Cpu)
    (inputs : fieldInputs kind s) (live : s.ms = none)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    (fieldRun kind s).regs.get .r14 = s.regs.get .r14 := by
  cases kind with
  | add =>
    obtain ⟨_, _, _, _, saved⟩ :=
      Crypto.P256.ModAdd.X86_64.serial_effect s live inputs.modulusSeparate inputs.returnSeparate returns
    exact saved .r14 (by decide +kernel)
  | sub =>
    obtain ⟨_, _, _, _, saved⟩ :=
      Crypto.P256.ModSub.X86_64.serial_effect s live inputs.modulusSeparate inputs.returnSeparate returns
    exact saved .r14 (by decide +kernel)
  | mul =>
    obtain ⟨frame, right, table⟩ := inputs
    obtain ⟨_, result⟩ := Crypto.P256.ModMul.X86_64.native_result_with_frame s
      (mul_inputs s frame live table right) frame.stack frame.result frame.stackResult returns
    exact result.saved (4 : Fin 6)

theorem shape_read (s : Cpu) (r : GPR) :
    fieldRead s r = readLimbs (byteView s.mem) (s.regs.get r) := by
  simp only [fieldRead, Crypto.P256.ModAdd.X86_64.readLimbs, readLimbs, byteView_read64]

theorem call_keeps {base : Val} {i : CallIndex} {s : Cpu}
    (entry : Entered base i s (entered i s)) (work : SlotGeometry s) (stack : ChildStack i s)
    (slot : Slot) :
    readLimbs (byteView (entered i s).mem) (argumentAddress s slot) =
      readLimbs (byteView s.mem) (argumentAddress s slot) := by
  have stable (p : Val) (inside : (slotRegion s slot).Contains p) :
      (byteView (entered i s).mem).cells p = (byteView s.mem).cells p := by
    have outside : ¬(linkRegion (entered i s)).Contains p := fun hit => stack.returnSeparate slot p ⟨hit, inside⟩
    have distance := caller_outside_delta _ stack.returnValid p outside
    change 8 ≤ (p - (entered i s).regs.get .rsp).toNat at distance
    rw [entry.stack] at distance
    rw [entry.memory, byteView_write64]
    exact write64_cells_outside _ _ _ _ distance
  have limbs := read_limbs_on (work.valid slot) stable 0 (by change 0 + 32 ≤ 32; decide)
  simpa only [slotRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using limbs

private theorem temporary_keeps {base : Val} {i : CallIndex} {s : Cpu}
    (entry : Entered base i s (entered i s)) (work : SlotGeometry s) (stack : ChildStack i s)
    (slot : Slot) (other : (operation i).dst ≠ slot) :
    readLimbs (fieldMemory (operation i).kind (entered i s)) (argumentAddress s slot) =
      readLimbs (byteView s.mem) (argumentAddress s slot) := by
  let a := entered i s
  have before := call_keeps entry work stack slot
  have temporary (words : Words) : readLimbs
        (writeLimbs (byteView a.mem) (argumentAddress s (operation i).dst) words) (argumentAddress s slot) =
      readLimbs (byteView a.mem) (argumentAddress s slot) := by
    have same := kept_limbs (byteView a.mem) (slotRegion s (operation i).dst) (slotRegion s slot) words rfl
      (work.valid _) (work.valid _) (work.disjoint _ _ other) 0 (by change 0 + 32 ≤ 32; decide)
    simpa only [slotRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same
  cases kind : (operation i).kind with
  | add =>
    unfold fieldMemory
    rw [entry.output]
    exact (temporary _).trans before
  | sub =>
    unfold fieldMemory
    rw [entry.output]
    exact (temporary _).trans before
  | mul =>
    have keep (p : Val) (inside : (slotRegion s slot).Contains p) :
        (byteView (pushedMemory a 6)).cells p = (byteView a.mem).cells p := by
      have outside : ¬(scratchRegion a).Contains p := fun hit => stack.savedSeparate kind slot p ⟨hit, inside⟩
      have distance := caller_outside_delta _ (stack.savedValid kind) p outside
      simp [byteView, Arm64.Memory.ofFn, pushed_byte a p distance]
    have same := read_limbs_on (work.valid slot) keep 0 (by change 0 + 32 ≤ 32; decide)
    have kept : readLimbs (byteView (pushedMemory a 6)) (argumentAddress s slot) =
        readLimbs (byteView a.mem) (argumentAddress s slot) := by
      simpa only [slotRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same
    exact kept.trans before

theorem field_step {base : Val} {i : CallIndex} {s : Cpu} {words : Words}
    (entry : Entered base i s (entered i s)) (work : SlotGeometry s) (stack : ChildStack i s)
    (inputs : fieldInputs (operation i).kind (entered i s))
    (returns : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true)
    (modulus : (fieldRead (entered i s) .rcx).value = prime)
    (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words) :
    values (performed i s) = step evalResidue (values s) (operation i) := by
  let a := entered i s
  have inputLink : canonical (a.mem.readSize .q (a.regs.get .rsp)) = true := by rw [entry.link]; exact returns
  have coefficientAddress : (performed i s).regs.get .r14 = s.regs.get .r14 :=
    (keeps_coefficient _ a inputs entry.live inputLink).trans entry.parentCoefficient
  have slotStack : (performed i s).regs.get .rsp = s.regs.get .rsp := by
    rw [effect.stack, entry.stack]
    bv_omega
  have address (j : Slot) : argumentAddress (performed i s) j = argumentAddress s j := by
    simp only [argumentAddress, coefficientAddress, slotStack]
  have left : (fieldRead (entered i s) .rsi).value = values s (operation i).left := by
    rw [shape_read, entry.left]
    exact congrArg Words.value (call_keeps entry work stack _)
  have right : (fieldRead (entered i s) .rdx).value = values s (operation i).right := by
    rw [shape_read, entry.right]
    exact congrArg Words.value (call_keeps entry work stack _)
  have numeric : words.value = evalResidue (operation i).kind
      (values s (operation i).left) (values s (operation i).right) := by
    rw [effect.value, modulus, left, right]
    cases (operation i).kind <;> rfl
  funext slot
  unfold values step
  rw [address slot, effect.memory, entry.output]
  by_cases hit : slot = (operation i).dst
  · subst slot
    rw [Function.update_self]
    change (readLimbs (writeLimbs (fieldMemory (operation i).kind a) (argumentAddress s (operation i).dst) words)
      (argumentAddress s (operation i).dst)).value = _
    rw [read_written_limbs]
    exact numeric
  · rw [Function.update_of_ne hit]
    have preserved := kept_limbs (fieldMemory (operation i).kind a) (slotRegion s (operation i).dst)
      (slotRegion s slot) words rfl (work.valid _) (work.valid _) (work.disjoint _ _ (fun h => hit h.symm))
      0 (by change 0 + 32 ≤ 32; decide)
    have stay : readLimbs (writeLimbs (fieldMemory (operation i).kind a) (argumentAddress s (operation i).dst) words)
        (argumentAddress s slot) = readLimbs (fieldMemory (operation i).kind a) (argumentAddress s slot) := by
      simpa only [slotRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using preserved
    exact congrArg Words.value (stay.trans (temporary_keeps entry work stack slot (fun h => hit h.symm)))

end Crypto.P256.PointDouble.X86_64
