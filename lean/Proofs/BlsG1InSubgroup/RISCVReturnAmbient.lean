import Proofs.BlsG1InSubgroup.RISCVLaunchAmbient
import Proofs.BlsG1InSubgroup.RISCVProbeAmbient

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (CallAccess)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.RISCV64 (Addr CPU Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords_perm writeWords_canRead writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.BlsG1Double.RISCV64 (ReadWindow testCycle)
open Crypto.Poly1305.RISCV64 (CodeGrants execute)
open Crypto.BlsG1Double (pointRegion)
open Crypto.Poly1305.RISCV64 (reservedStack savedOffset frameSlotAddress)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun checkFragment)

set_option maxRecDepth 14000
set_option maxHeartbeats 7000000

theorem retire_release_ambient {base : Addr} {initial s actual : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base + 322#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64)
    (read : ReadWindow (fullStack initial) s.mem)
    (link : (initial.reg 1#5).toNat % 2 = 0)
    (saved : SavedImage initial s)
    (stackValid : (fullStack initial).Valid)
    (ram : ∀ p, (scopeAt base initial).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    ∃ final out, SailRun env tick machine actual (observations (wrapperSpan 112 15) s) final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      out.reg 2#5 = initial.reg 2#5 ∧ out.pc = initial.reg 1#5 ∧
      out.reg 10#5 = s.reg 10#5 ∧ out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register) ∧
      (∀ p, (scopeAt base initial).protected p → out.mem.cells p = s.mem.cells p) ∧
      ∀ e ∈ observations (wrapperSpan 112 15) s, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  let clipped := Crypto.BlsFp6Mul.RISCV64.view (scopeAt base initial) s
  have clippedRead : ReadWindow (fullStack initial) clipped.mem := by
    change ReadWindow (fullStack initial) (Crypto.BlsFp6Mul.RISCV64.view (scopeAt base initial) s).mem
    rw [Crypto.BlsFp6Mul.RISCV64.view_mem]
    exact Crypto.BlsFp6Mul.RISCV64.restrict_reads stackValid read (fun p hp => .inr (.inl hp))
  have clippedStack : clipped.reg 2#5 = initial.reg 2#5 - 448#64 := stack
  have trace : observations (wrapperSpan 112 15) clipped = observations (wrapperSpan 112 15) s := by
    let front := (wrapperSpan 112 15).take 14
    let last : Crypto.AES128CTR.RISCV64.Op := .core (Crypto.Poly1305.RISCV64.scalar .ret 2)
    have parts : wrapperSpan 112 15 = front ++ [last] := by decide +kernel
    rw [parts]
    exact Crypto.AES128CTR.RISCV64.public_final_fetch (s := clipped) (t := s) (known := [2#5])
      (by decide +kernel) ⟨rfl,fun _ _ => rfl⟩ (fun _ => rfl)
  obtain ⟨final,out,run,state,system,agreement,access⟩ :=
    retire_fragment_ambient (tick := tick) release_checked pc align entry placed incoming
      (release_grants s (release_slot_grants stack read))
      (release_grants clipped (release_slot_grants clippedStack clippedRead)) trace ram board view
  have restored := release_restores initial s stack link saved
  have keep (r : Crypto.RISCV64.Reg) : out.reg r = (runDecoded (wrapperSpan 112 15) s).reg r := by
    unfold CPU.reg
    rw [agreement.registers]
  exact ⟨final,out,run,state,system,(keep _).trans restored.stack,agreement.pc.symm.trans restored.pc,
    (keep _).trans restored.status,(keep _).trans restored.platform.1,(keep _).trans restored.platform.2,
    fun slot mem => (keep _).trans (restored.saved _ mem),
    fun p held => (agreement.memory p held).symm.trans (congrArg (·.cells p) restored.memory), access⟩

theorem retire_result_ambient {base : Addr} {initial s actual : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} {pInf goodX zeroY : Bool}
    (pc : s.pc = base + 304#64) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (destination : s.reg 18#5 = initial.reg 11#5) (valid : (resultRegion initial).Valid)
    (write : (Access.write (s.reg 18#5) .double).permitted s.mem = true)
    (p : s.reg 19#5 = boolWord pInf) (x : s.reg 20#5 = boolWord goodX)
    (y : (s.reg 5#5 = 0#64) ↔ zeroY = true)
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
  let clipped := Crypto.BlsFp6Mul.RISCV64.view (scopeAt base initial) s
  have localWrite : (Access.write (clipped.reg 18#5) .double).permitted clipped.mem = true := by
    change (Access.write (s.reg 18#5) .double).permitted
      (Crypto.BlsFp6Mul.RISCV64.view (scopeAt base initial) s).mem = true
    rw [Crypto.BlsFp6Mul.RISCV64.view_mem]
    simp only [Access.permitted, Bool.and_eq_true] at write ⊢
    refine ⟨write.1,?_⟩
    rw [Crypto.BlsFp6Mul.RISCV64.restricted_write (fun j hj => ?_)]
    · exact write.2
    · rw [destination]
      exact .inr (caller_region_contains_offset (resultRegion initial) valid j hj)
  let after := (Crypto.AES128CTR.RISCV64.publicPath (wrapperSpan 107 5) [18#5]).getD []
  have traceCheck : Crypto.AES128CTR.RISCV64.publicPath (wrapperSpan 107 5) [18#5] = some after := by decide +kernel
  obtain ⟨final,out,run,state,system,agreement,access⟩ :=
    retire_fragment_ambient (tick := tick) checked pc align entry placed incoming
      (result_grants s write) (result_grants clipped localWrite) (view_observations _ s traceCheck) ram board view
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

#print axioms retire_release_ambient
#print axioms retire_result_ambient

end Crypto.BlsG1InSubgroup.RISCV64
