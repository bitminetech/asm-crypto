import Proofs.BlsG1InSubgroup.RISCVFieldFixed

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement Access memoryEvent)
open Crypto.RISCV64.SailPort (StateAgrees)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.Baseline (CallAccess)
open scoped EthLib.Cryptography.Bls.Fp
open Crypto.RISCV64.SailPort (Machine ScheduledCode RAMWindow ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_read_of_bytes)
open Crypto.Keccak256 (byteLength)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 18000

structure FieldContext (base : Addr) (original s : CPU)
    (env : MemorySchedule (scopeAt base original).protected) (machine : Machine) : Prop where
  memory : FieldCallerMemory base original s
  saved : SavedImage original s
  wrapper : ScheduledCode env riscvInstructions base s
  wrapperValid : (wrapperRegion base).Valid
  wrapperApart : (fullStack original).Disjoint (wrapperRegion base)
  productCode : ScheduledCode env Crypto.BlsFpMul.Standard.riscvInstructions (productAnchor base original).pc s
  product : Product.FixedResources base original s
  sumCode : ScheduledCode env Crypto.BlsFpAdd.StandardImage.riscvInstructions (sumBase base) s
  sum : Sum.FixedResources base original s
  ram : ∀ p, (scopeAt base original).protected p → RAMWindow p 1
  board : ScalarBoard machine
  state : StateAgrees machine s

theorem FieldCallerMemory.read_window {base : Addr} {original s : CPU}
    (memory : FieldCallerMemory base original s) :
    Crypto.BlsG1Double.RISCV64.ReadWindow (fullStack original) s.mem := by
  intro offset aligned fits
  simp only [Crypto.RISCV64.Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_,caller_read_of_bytes _ _ _ (fun j hj => ?_)⟩
  · change ((original.reg 2#5 - 2496#64 + BitVec.ofNat 64 offset).toNat % 8) = 0
    have sp := memory.stackAligned
    bv_omega
  · rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact memory.stackRead _ (caller_region_contains_offset _ memory.stackValid _ (by change j < 8 at hj; omega))

theorem FieldContext.phase {base : Addr} {i : Fin 10} {original s : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {machine : Machine}
    (context : FieldContext base original s env machine)
    (pc : s.pc = base + (fieldSite i).offset) : FieldPhaseInput base i original s s env machine :=
  ⟨pc,context.memory.stackPosition,context.memory.originalPointPointer,context.memory.stackValid,
    context.memory.pointValid,context.wrapper,context.wrapper,BorrowAgreement.refl _ _,
    context.ram,context.board,context.state⟩

theorem FieldContext.after_frame {base : Addr} {original s t : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {machine final : Machine}
    (context : FieldContext base original s env machine)
    (frame : ∀ p, (scopeAt base original).protected p → ¬(fullStack original).Contains p →
      t.mem.cells p = s.mem.cells p)
    (saved : SavedImage original t) (caller : FieldCallerMemory base original t)
    (system : SystemRegistersAgree machine final) (state : StateAgrees final t) :
    FieldContext base original t env final := by
  have wrapper := code_from_frame frame context.wrapper context.wrapperValid (fun j _ hj => by
    have held := caller_region_contains_offset (wrapperRegion base) context.wrapperValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inl held)))))) context.wrapperApart
  have product := code_from_frame frame context.productCode context.product.codeValid (fun j _ hj => by
    have held := caller_region_contains_offset
      (Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (productAnchor base original).pc)
      context.product.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inl held))))))) context.product.codeApart
  have sum := code_from_frame frame context.sumCode context.sum.codeValid (fun j _ hj => by
    have held := caller_region_contains_offset
      (Crypto.BlsFpAdd.RISCV64.Standard.codeRegion (sumBase base)) context.sum.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl held))))))))) context.sum.codeApart
  exact ⟨caller,saved,wrapper,context.wrapperValid,context.wrapperApart,product,
    context.product.after_cells frame product,sum,context.sum.after_cells frame sum,context.ram,
    context.board.of_system system,state⟩

theorem FieldContext.after_step {base : Addr} {i : Fin 10} {original s t : CPU} {answer : Fp}
    {env : MemorySchedule (scopeAt base original).protected} {machine final : Machine}
    (context : FieldContext base original s env machine)
    (step : FieldStep base i original s t answer) (caller : FieldCallerMemory base original t)
    (system : SystemRegistersAgree machine final) (state : StateAgrees final t) :
    FieldContext base original t env final :=
  context.after_frame step.memory (step.saved context.saved) caller system state

theorem FieldContext.mark {base : Addr} {original s t : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {machine final : Machine}
    (context : FieldContext base original s env machine)
    (stack : t.reg 2#5 = s.reg 2#5) (point : t.reg 9#5 = s.reg 9#5)
    (same : ∀ p, (scopeAt base original).protected p → t.mem.cells p = s.mem.cells p)
    (system : SystemRegistersAgree machine final) (state : StateAgrees final t) :
    FieldContext base original t env final := by
  apply context.after_frame (fun p h _ => same p h) _ (context.memory.mark stack point (fun p h => (same p h).symm))
    system state
  apply context.saved.preserved context.memory.stackValid
  intro p hp
  apply same p
  rw [saved_slice] at hp
  exact .inr (.inl (Crypto.BlsFp12Conjugate.slice_inside _ _ _ context.memory.stackValid
    (by change 2384 + 112 ≤ 2496; decide) (by decide) p hp))

namespace Product

open Crypto.BlsFpMul.RISCV64.StandardCall (stagedCode)

theorem retire_context {base : Addr} {i : Fin 10} {original s : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine} {x y : Fp}
    (context : FieldContext base original s env machine)
    (pc : s.pc = base + (fieldSite i).offset) (site : i.val < 9)
    (left : FieldValue s ((fieldSite i).left base s) x)
    (right : FieldValue s ((fieldSite i).right base s) y) :
    let events := observations (fieldLaunch i) s ++
      Crypto.Poly1305.RISCV64.observations stagedCode (runDecoded (fieldLaunch i) s)
    ∃ final out, MixedRun env tick machine s events final out ∧
      FieldContext base original out env final ∧ SystemRegistersAgree machine final ∧
      FieldStep base i original s out (x*y) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
  obtain ⟨final,out,run,view,system,agreed,step,access⟩ :=
    retire_geometry (tick := tick) (context.phase pc) context.memory context.product site left right context.productCode
  have memory := caller_after_retirement step context.memory pc agreed
  exact ⟨final,out,run,context.after_step step memory system view,system,step,access⟩

#print axioms retire_context

end Product

namespace Sum

open Crypto.BlsFpAdd.RISCV64.Standard (fullCode)

theorem retire_context {base : Addr} {i : Fin 10} {original s : CPU}
    {env : MemorySchedule (scopeAt base original).protected} {tick : Nat} {machine : Machine} {x y : Fp}
    (context : FieldContext base original s env machine)
    (pc : s.pc = base + (fieldSite i).offset) (site : i.val = 9)
    (left : FieldValue s ((fieldSite i).left base s) x)
    (right : FieldValue s ((fieldSite i).right base s) y) :
    let events := observations (fieldLaunch i) s ++ observations fullCode (runDecoded (fieldLaunch i) s)
    ∃ final out, MixedRun env tick machine s events final out ∧
      FieldContext base original out env final ∧ SystemRegistersAgree machine final ∧
      FieldStep base i original s out (x+y) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base original) (memoryEvent a) := by
  obtain ⟨final,out,run,view,system,agreed,step,access⟩ :=
    retire_geometry (tick := tick) (context.phase pc) context.memory context.sum site left right context.sumCode
  have memory := caller_after_retirement step context.memory pc agreed
  exact ⟨final,out,run,context.after_step step memory system view,system,step,access⟩

#print axioms retire_context

end Sum

#print axioms FieldContext.after_step

end Crypto.BlsG1InSubgroup.RISCV64
