import Proofs.BlsG1InSubgroup.RISCVCodeFrame
import Proofs.BlsG1InSubgroup.RISCVSavedFrame
import Proofs.BlsG1InSubgroup.RISCVWrapperRetirement
import Proofs.BlsG1InSubgroup.RISCVMixedRun

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (CallAccess)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_canRead writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.BlsG1Double.RISCV64 (ReadWindow testCycle)
open Crypto.Poly1305.RISCV64 (CodeGrants execute)
open Crypto.BlsG1Double (pointRegion)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset frameSlotAddress)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun checkFragment)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

theorem capture_checked : checkFragment riscvInstructions 0 (wrapperSpan 0 16) = true := by
  decide +kernel

theorem capture_slot_grants (s : CPU)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem) :
    ∀ slot ∈ frameSlots,
      (Access.write (reservedStack s 336 + savedOffset 336 slot) .double).permitted s.mem = true := by
  intro slot member
  have indices : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  rw [indices] at member
  obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp member
  have inside := List.mem_range.mp inRange
  have index : (frameSlot i).index = i := frameSlot_index ⟨i, inside⟩
  have addr : reservedStack s 336 + savedOffset 336 (frameSlot i) =
      (fullStack s).base + BitVec.ofNat 64 (2384 + 8 * i) := by
    unfold reservedStack savedOffset fullStack
    rw [index]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
    bv_omega
  rw [addr]
  exact write (2384 + 8 * i) (by omega) (by change 2384 + 8 * i + 8 ≤ 2496; omega)

theorem wrapper_grants {base : Addr} {s : CPU} {P : Addr → Prop} {env : MemorySchedule P}
    (align : base.toNat % 2 = 0) (entry : ScheduledCode env riscvInstructions base s) :
    CodeGrants riscvInstructions base s := by
  refine ⟨align, ?_⟩
  apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
  intro j hj
  exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp entry.place.executable j (by omega)

theorem retire_capture {base : Addr} {s actual : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base s).protected s actual)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem)
    (permission : ScopedPermissions (scopeAt base s) s.mem)
    (ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (wrapperSpan 0 16) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base s).protected (runDecoded (wrapperSpan 0 16) s) out ∧
      (∀ e ∈ observations (wrapperSpan 0 16) s, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a)) := by
  exact retire_fragment capture_checked (by simpa using pc) entry.image (wrapper_grants align entry)
    (capture_grants s (capture_slot_grants s write)) incoming permission placed ram board view

theorem capture_actual {base : Addr} {initial out : CPU}
    (valid : (fullStack initial).Valid)
    (agreement : BorrowAgreement (scopeAt base initial).protected (runDecoded (wrapperSpan 0 16) initial) out) :
    out.reg 9#5 = initial.reg 10#5 ∧ out.reg 18#5 = initial.reg 11#5 ∧
    out.reg 2#5 = initial.reg 2#5 - 448#64 ∧ out.pc = initial.pc + 32#64 ∧
    SavedImage initial out ∧
    (∀ p, (scopeAt base initial).protected p → ¬(savedArea initial).Contains p →
      out.mem.cells p = initial.mem.cells p) := by
  have captured := capture_effect initial
  have sameReg (r : Crypto.RISCV64.Reg) : (runDecoded (wrapperSpan 0 16) initial).reg r = out.reg r := by
    unfold CPU.reg
    rw [agreement.registers]
  refine ⟨(sameReg _).symm.trans captured.point, (sameReg _).symm.trans captured.destination,
    (sameReg _).symm.trans captured.stack, agreement.pc.symm.trans captured.pc, ?_, ?_⟩
  · apply (capture_saved captured).preserved valid
    intro p inside
    apply Eq.symm
    apply agreement.memory
    apply Or.inr
    apply Or.inl
    rw [saved_slice] at inside
    exact slice_inside _ _ _ valid (by simp [fullStack]) (by decide) p inside
  · intro p held outside
    exact (agreement.memory p held).symm.trans (capture_outside captured valid p outside)

theorem wrapper_code_after_capture {base : Addr} {initial out : CPU}
    {env : MemorySchedule (scopeAt base initial).protected}
    (entry : ScheduledCode env riscvInstructions base initial)
    (stackValid : (fullStack initial).Valid) (codeValid : (wrapperRegion base).Valid)
    (apart : (fullStack initial).Disjoint (wrapperRegion base))
    (agreement : BorrowAgreement (scopeAt base initial).protected (runDecoded (wrapperSpan 0 16) initial) out) :
    ScheduledCode env riscvInstructions base out := by
  apply code_after_child entry
  intro j hj
  have inCode : (wrapperRegion base).Contains (base + BitVec.ofNat 64 j) :=
    caller_region_contains_offset (wrapperRegion base) codeValid j hj
  have held : (scopeAt base initial).protected (base + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inr (.inr (.inl inCode)))))
  have frame := (capture_actual stackValid agreement).2.2.2.2.2
  apply frame _ held
  intro inSave
  rw [saved_slice] at inSave
  exact apart _ ⟨slice_inside _ _ _ stackValid (by simp [fullStack]) (by decide) _ inSave, inCode⟩

def inputProbeEvents (s : CPU) :=
  observations (Probe.inputZ.args.map .core) s ++ loopObservations testCycle (execute Probe.inputZ.args s) 6

theorem retire_input_probe {base : Addr} {s actual : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base s).protected s actual)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem)
    (read : ReadWindow (pointRegion (s.reg 10#5)) s.mem)
    (stackValid : (fullStack s).Valid) (codeValid : (wrapperRegion base).Valid)
    (apart : (fullStack s).Disjoint (wrapperRegion base))
    (permission : ScopedPermissions (scopeAt base s) s.mem)
    (ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    let captured := runDecoded (wrapperSpan 0 16) s
    let events := observations (wrapperSpan 0 16) s ++ inputProbeEvents captured
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base s).protected (Probe.inputZ.scanned captured) out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a) := by
  let captured := runDecoded (wrapperSpan 0 16) s
  have effect : CaptureEffect s captured := capture_effect s
  obtain ⟨middle, live, first, current, system, frame, firstAccess⟩ :=
    retire_capture (tick := tick) pc align entry placed incoming write permission ram board view
  have afterCode := wrapper_code_after_capture entry stackValid codeValid apart frame
  have nativeCode : ScheduledCode env riscvInstructions base captured :=
    wrapper_code_after_capture entry stackValid codeValid apart ⟨rfl,rfl,fun _ _ => rfl⟩
  have position : captured.pc = base + BitVec.ofNat 64 Probe.inputZ.start := by
    rw [effect.pc, pc]
    rfl
  have readable : ReadWindow ⟨Probe.inputZ.address captured,48⟩ captured.mem := by
    intro offset aligned fits
    have addr : Probe.inputZ.address captured + BitVec.ofNat 64 offset =
        s.reg 10#5 + BitVec.ofNat 64 (96 + offset) := by
      change captured.reg 9#5 + 96#64 + BitVec.ofNat 64 offset = _
      rw [effect.point,BitVec.ofNat_add,BitVec.add_assoc]
    have actual := read (96 + offset) (by omega) (by change offset + 8 ≤ 48 at fits; change 96 + offset + 8 ≤ 144; omega)
    rw [show (⟨Probe.inputZ.address captured,48⟩ : Crypto.Baseline.Region).base + BitVec.ofNat 64 offset =
      _ from addr]
    simp only [Access.permitted, effect.memory, pointRegion, Bool.and_eq_true] at actual ⊢
    exact ⟨actual.1, writeWords_canRead _ _ _ _ _ _ actual.2⟩
  have localRights : ScopedPermissions (scopeAt base s) captured.mem :=
    permission.preserved (fun p => by rw [effect.memory,writeWords_perm])
  obtain ⟨final,out,probe,finalView,stable,agree,lastAccess⟩ :=
    Probe.retire (tick := tick + (observations (wrapperSpan 0 16) s).length)
      .inputZ position nativeCode.image (wrapper_grants align nativeCode) readable frame localRights afterCode ram
      (board.of_system system) current
  refine ⟨final,out,MixedRun.aes first ?_,finalView,system.trans stable,agree,?_⟩
  · simpa only [List.append_nil] using MixedRun.aes probe (MixedRun.nil _ _ _)
  · intro e member a access
    rcases List.mem_append.mp member with h | h
    · exact firstAccess e h a access
    · exact lastAccess e h a access

theorem release_slot_grants {initial s : CPU}
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64)
    (read : ReadWindow (fullStack initial) s.mem) :
    ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 336 s slot) .double).permitted s.mem = true := by
  intro slot member
  have indices : frameSlots = (List.range 13).map frameSlot := by decide +kernel
  rw [indices] at member
  obtain ⟨i, inRange, rfl⟩ := List.mem_map.mp member
  have inside := List.mem_range.mp inRange
  have index : (frameSlot i).index = i := frameSlot_index ⟨i, inside⟩
  have addr : frameSlotAddress 336 s (frameSlot i) =
      (fullStack initial).base + BitVec.ofNat 64 (2384 + 8 * i) := by
    unfold frameSlotAddress savedOffset fullStack
    rw [index,stack]
    simp only [BitVec.ofNat_add, BitVec.ofNat_mul]
    bv_omega
  rw [addr]
  exact read (2384 + 8 * i) (by omega) (by change 2384 + 8 * i + 8 ≤ 2496; omega)

theorem retire_release {base : Addr} {initial s actual : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base + 322#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64)
    (read : ReadWindow (fullStack initial) s.mem)
    (link : (initial.reg 1#5).toNat % 2 = 0)
    (saved : SavedImage initial s)
    (permission : ScopedPermissions (scopeAt base initial) s.mem)
    (ram : ∀ p, (scopeAt base initial).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (wrapperSpan 112 15) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      out.reg 2#5 = initial.reg 2#5 ∧ out.pc = initial.reg 1#5 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register) ∧
      (∀ p, (scopeAt base initial).protected p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ observations (wrapperSpan 112 15) s, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  obtain ⟨final,out,run,state,system,agreement,access⟩ :=
    retire_fragment (tick := tick) release_checked pc entry.image (wrapper_grants align entry)
      (release_grants s (release_slot_grants stack read)) incoming permission placed ram board view
  have restored := release_restores initial s stack link saved
  have keep (r : Crypto.RISCV64.Reg) : out.reg r = (runDecoded (wrapperSpan 112 15) s).reg r := by
    unfold CPU.reg
    rw [agreement.registers]
  exact ⟨final,out,run,state,system,(keep _).trans restored.stack,agreement.pc.symm.trans restored.pc,
    (keep _).trans restored.status,(keep _).trans restored.platform.1,(keep _).trans restored.platform.2,
    fun slot mem => (keep _).trans (restored.saved _ mem),
    fun p held => (agreement.memory p held).symm.trans (congrArg (·.cells p) restored.memory), access⟩

theorem retire_result {base : Addr} {initial s actual : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} {pInf goodX zeroY : Bool}
    (pc : s.pc = base + 304#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (destination : s.reg 18#5 = initial.reg 11#5) (valid : (resultRegion initial).Valid)
    (write : (Access.write (s.reg 18#5) .double).permitted s.mem = true)
    (p : s.reg 19#5 = boolWord pInf) (x : s.reg 20#5 = boolWord goodX)
    (y : (s.reg 5#5 = 0#64) ↔ zeroY = true)
    (permission : ScopedPermissions (scopeAt base initial) s.mem)
    (ram : ∀ p, (scopeAt base initial).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (wrapperSpan 107 5) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base initial).protected (runDecoded (wrapperSpan 107 5) s) out ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = s.reg 2#5 ∧ out.pc = base + 322#64 ∧
      out.mem.read64 (initial.reg 11#5) = boolWord (pInf || (goodX && zeroY)) ∧
      (∀ a, (scopeAt base initial).protected a → ¬(resultRegion initial).Contains a →
        out.mem.cells a = s.mem.cells a) ∧
      ∀ e ∈ observations (wrapperSpan 107 5) s, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  have checked : checkFragment riscvInstructions 304 (wrapperSpan 107 5) = true := by decide +kernel
  obtain ⟨final,out,run,state,system,agreement,access⟩ :=
    retire_fragment (tick := tick) checked pc entry.image (wrapper_grants align entry)
      (result_grants s write) incoming permission placed ram board view
  have effect := result_effect s pInf goodX zeroY p x y
  have keep (r : Crypto.RISCV64.Reg) : out.reg r = (runDecoded (wrapperSpan 107 5) s).reg r := by
    unfold CPU.reg
    rw [agreement.registers]
  have stored : (runDecoded (wrapperSpan 107 5) s).mem =
      Crypto.HMACSHA256.ARM64.writeWords s.mem (initial.reg 11#5) (fun _ => boolWord (pInf || (goodX && zeroY))) 1 := by
    rw [effect.memory,show s.reg 18 = initial.reg 11#5 from destination]
    simp [Crypto.HMACSHA256.ARM64.writeWords]
  have position : out.pc = base + 322#64 := by
    rw [← agreement.pc,effect.pc,pc,BitVec.add_assoc]
    rfl
  refine ⟨final,out,run,state,system,agreement,(keep _).trans effect.status,(keep _).trans effect.stack,position,?_,?_,access⟩
  · change out.mem.read64 (resultRegion initial).base = _
    rw [read64_eq_of_cells _ (fun j => (agreement.memory _ (.inr (.inr
      (caller_region_contains_offset (resultRegion initial) valid j.val j.isLt)))).symm),stored]
    simpa using (writeWords_word s.mem (initial.reg 11#5) (fun _ => boolWord (pInf || (goodX && zeroY))) 1 0 (by decide) (by decide))
  · intro addr held away
    refine (agreement.memory addr held).symm.trans ?_
    rw [stored]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ valid _ away)

#print axioms capture_slot_grants
#print axioms retire_capture
#print axioms capture_actual
#print axioms wrapper_code_after_capture
#print axioms retire_input_probe
#print axioms release_slot_grants
#print axioms retire_release
#print axioms retire_result

end Crypto.BlsG1InSubgroup.RISCV64
