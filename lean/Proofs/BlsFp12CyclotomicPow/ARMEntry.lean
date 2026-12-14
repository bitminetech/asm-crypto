import Proofs.BlsFp12CyclotomicPow.ARMContext

set_option autoImplicit false
set_option maxRecDepth 20000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word slice_inside slice_valid)
open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem read64_eq_of_cells writeWords_canRead writeWords_outside decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine_permitted fragment_replay run_append)
open Crypto.ARM64.Linked (replay_linked)

theorem readable_bytes (m : Arm64.Memory) (start : Word) (n : Nat)
    (byte : ∀ i < n, m.canRead (start + BitVec.ofNat 64 i) 1 = true) :
    m.canRead start n = true := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    have first : m.canRead start 1 = true := by simpa using byte 0 (by omega)
    have rest := ih (start + 1#64) (fun i hi => by
      rw [BitVec.add_assoc, ← show BitVec.ofNat 64 1 = 1#64 from rfl, ← BitVec.ofNat_add]
      exact byte (1 + i) (by omega))
    simp only [Arm64.Memory.canRead, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
      Bool.and_true, Bool.and_eq_true] at first
    unfold Arm64.Memory.canRead at rest ⊢
    simp only [Bool.and_eq_true] at rest
    change ((_ && _) && (_ && _)) = true
    simp only [Bool.and_eq_true]
    exact ⟨⟨first.1, rest.1⟩, first.2, rest.2⟩

theorem writable_bytes (m : Arm64.Memory) (start : Word) (n : Nat)
    (byte : ∀ i < n, m.canWrite (start + BitVec.ofNat 64 i) 1 = true) :
    m.canWrite start n = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i hi
  have granted := byte i hi
  simpa [Arm64.Memory.canWrite, Arm64.Memory.allPerm] using granted

theorem save_valid {base : Word} (c : Invocation base) : (saveArea c.cpu).Valid :=
  slice_valid _ _ _ c.stackValid (by change _ ≤ 3664; decide) (by decide)

theorem save_inside {base : Word} (c : Invocation base) (p : Word) :
    (saveArea c.cpu).Contains p → (stack c.cpu).Contains p :=
  slice_inside _ _ _ c.stackValid (by change _ ≤ 3664; decide) (by decide) p

private theorem saved_outside {base : Word} (c : Invocation base) {p : Word}
    (away : ¬(saveArea c.cpu).Contains p) : (enteredState c.cpu 96#64).mem.cells p = c.cpu.mem.cells p := by
  have delta := caller_outside_delta _ (save_valid c) p away
  rw [save_base] at delta
  exact writeWords_outside _ _ _ 12 p delta

structure Captured {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  pc : s.pc = base + 44#64
  stack : s.sp = (scratch c.cpu).base
  destination : s.readReg64 .x19 = (resultRegion c.cpu).base
  input : s.readReg64 .x20 = (baseRegion c.cpu).base
  exponent : s.readReg64 .x21 = exponent c.cpu
  live : s.status = .Running
  memory : s.mem = frameMem c.cpu 96#64

theorem save_alignment (sp : Word) (aligned : sp &&& 15#64 = 0#64) :
    (sp - 96#64) &&& 15#64 = 0#64 := by
  have before : sp.toNat % 16 = 0 := by
    have masked := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at masked
    change sp.toNat &&& (2^4 - 1) = 0 at masked
    rwa [Nat.and_two_pow_sub_one_eq_mod] at masked
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (sp - 96#64).toNat &&& (2^4 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_sub,
    Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, before]
  decide +kernel

theorem observed {image : Arm64.Program} {code : List Arm64.Instr} {s out : Arm64.State}
    {seen : List InstructionObservation} (run : Crypto.Poly1305.ARM64.Replay image s code seen out) :
    seen = decodedEvents code s := by
  induction run with
  | nil => rfl
  | step _ _ _ _ ih => rw [decodedEvents, ih]; rfl

theorem entry {base : Word} (c : Invocation base) :
    LinkedExecution base c.cpu (decodedEvents capture c.cpu) (runDecoded capture c.cpu) ∧
      Captured c (runDecoded capture c.cpu) := by
  let parent := enteredState c.cpu 96#64
  have aligned : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
    save_alignment _ (by simpa [Arm64.State.spAligned] using c.stackAligned)
  have writes (i : Fin 12) : c.cpu.mem.canWrite (c.cpu.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    apply writable_bytes
    intro k hk
    apply c.writeStack
    apply save_inside c
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← save_base]
    exact caller_region_contains_offset _ (save_valid c) _ (by change _ < 96; have := i.isLt; omega)
  have r : c.cpu.mem.canRead (exponentRegion c.cpu).base 8 = true := by
    apply readable_bytes
    intro i hi
    exact c.readExponent _ (caller_region_contains_offset _ c.exponentValid _ hi)
  have located (which : Arm64.Reg) (gpr : which = .x0 ∨ which = .x1 ∨ which = .x2) :
      parent.readReg64 which = c.cpu.readReg64 which := by
    rcases gpr with rfl | rfl | rfl <;> rfl
  have ready : parent.mem.canRead (parent.readReg64 .x1) 8 = true := by
    rw [located .x1 (.inr (.inl rfl))]
    exact writeWords_canRead _ _ _ _ _ _ r
  have exp : parent.mem.read64 (parent.readReg64 .x1) = exponent c.cpu := by
    rw [located .x1 (.inr (.inl rfl))]
    apply read64_eq_of_cells _
    intro i
    apply saved_outside c
    intro hit
    exact c.stackExponent _ ⟨save_inside c _ hit,
      caller_region_contains_offset _ c.exponentValid _ i.isLt⟩
  have prop := saved_args parent ready
  have out : runDecoded capture c.cpu = runDecoded saveArgs parent := by
    rw [capture_split, run_append, enter_code _ _ c.stackAligned aligned writes]
  have facts : Captured c (runDecoded capture c.cpu) := by
    rw [out]
    refine ⟨?_, ?_, prop.1.trans (located .x2 (.inr (.inr rfl))), prop.2.1.trans (located .x0 (.inl rfl)),
      prop.2.2.1.trans exp, prop.2.2.2.2.2.2.trans c.live, prop.2.2.2.1⟩
    · rw [prop.2.2.2.2.1]
      change c.cpu.pc + 28#64 + 16#64 = _
      rw [c.pc, BitVec.add_assoc]
      rfl
    · rw [prop.2.2.2.2.2.1]
      rw [scratch_base]
      change c.cpu.sp - 96#64 - 576#64 = _
      bv_omega
  have offset : c.cpu.pc = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have code := straight_line_fragments.1
  obtain ⟨events, replay⟩ := fragment_replay code offset (c.placed .wrapper) facts.live
  have actual : LinkedExecution base c.cpu events (runDecoded capture c.cpu) :=
    replay_linked (imageAt := Image.program base) (routine := .wrapper)
      (by simpa only [Image.program] using replay) (checkStraightLine_permitted code)
  exact ⟨observed replay ▸ actual, facts⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
