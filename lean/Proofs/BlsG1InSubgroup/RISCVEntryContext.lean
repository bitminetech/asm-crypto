import Proofs.BlsG1InSubgroup.RISCVFrontValues
import Proofs.BlsG1InSubgroup.RISCVParentGrants

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScheduledCode RAMWindow ScalarBoard StateAgrees SystemRegistersAgree)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_inside)

structure EntryMemory (base : Addr) (s : CPU) : Prop where
  stackAligned : (s.reg 2#5).toNat % 16 = 0
  pointAligned : (s.reg 10#5).toNat % 8 = 0
  stackValid : (fullStack s).Valid
  point : Readable s.mem (originalPoint s)
  beta : Readable s.mem (betaLiteral base)
  pointApart : (fullStack s).Disjoint (originalPoint s)
  betaApart : (fullStack s).Disjoint (betaLiteral base)
  stackRead : ∀ a, (fullStack s).Contains a → s.mem.canRead a 1 = true
  stackWrite : ∀ a, (fullStack s).Contains a → s.mem.canWrite a 1 = true

private theorem entry_argument_view {base : Addr} {s : CPU} (entry : EntryMemory base s) :
    FieldCallerMemory base s ((s.put 2#5 (s.reg 2#5 - 448#64)).put 9#5 (s.reg 10#5)) where
  stackPosition := by simp [Crypto.RISCV64.reg_put]
  originalPointPointer := by simp [Crypto.RISCV64.reg_put]
  stackAligned := entry.stackAligned
  pointAligned := entry.pointAligned
  stackValid := entry.stackValid
  pointValid := entry.point.valid
  betaValid := entry.beta.valid
  pointApart := entry.pointApart
  betaApart := entry.betaApart
  stackRead := entry.stackRead
  stackWrite := entry.stackWrite
  pointRead := entry.point.read
  betaRead := entry.beta.read

private theorem entry_point_window {base : Addr} {s : CPU} (entry : EntryMemory base s) :
    Crypto.BlsG1Double.RISCV64.ReadWindow (pointRegion (s.reg 10#5)) s.mem := by
  intro offset aligned fits
  simp only [Crypto.RISCV64.Access.permitted, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, Crypto.ARM64.Imported.caller_read_of_bytes _ _ _ (fun j hj => ?_)⟩
  · change ((s.reg 10#5 + BitVec.ofNat 64 offset).toNat % 8) = 0
    have align := entry.pointAligned
    bv_omega
  · change s.mem.canRead (s.reg 10#5 + BitVec.ofNat 64 offset + BitVec.ofNat 64 j) 1 = true
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact entry.point.read _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      entry.point.valid _ (by change offset + j < 144; change j < 8 at hj; change offset + 8 ≤ 144 at fits; omega))

structure EntryContext (base : Addr) (s : CPU)
    (env : MemorySchedule (scopeAt base s).protected) (m : Machine) : Prop where
  memory : EntryMemory base s
  wrapper : ScheduledCode env riscvInstructions base s
  wrapperValid : (wrapperRegion base).Valid
  wrapperApart : (fullStack s).Disjoint (wrapperRegion base)
  productCode : ScheduledCode env Crypto.BlsFpMul.Standard.riscvInstructions (productAnchor base s).pc s
  product : Product.FixedResources base s s
  sumCode : ScheduledCode env Crypto.BlsFpAdd.StandardImage.riscvInstructions (sumBase base) s
  sum : Sum.FixedResources base s s
  ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1
  board : ScalarBoard m
  state : StateAgrees m s

open Crypto.AES128CTR.RISCV64 (observations runDecoded)

def inputEvents (s : CPU) :=
  let captured := runDecoded (wrapperSpan 0 16) s
  (observations (wrapperSpan 0 16) s ++ inputProbeEvents captured) ++
    observations inputMarker (Probe.inputZ.scanned captured)

theorem EntryContext.retire {base : Addr} {s : CPU}
    {env : MemorySchedule (scopeAt base s).protected} {tick : Nat} {m : Machine}
    (context : EntryContext base s env m)
    (pc : s.pc = base) (align : base.toNat % 2 = 0) :
    ∃ n out, MixedRun env tick m s (inputEvents s) n out ∧
      FieldContext base s out env n ∧ SystemRegistersAgree m n ∧
      out.pc = base + 60#64 ∧ out.reg 18#5 = s.reg 11#5 ∧
      out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 ∧
      out.reg 19#5 = boolWord
        ((Probe.inputZ.scanned (runDecoded (wrapperSpan 0 16) s)).reg 5#5 == 0) ∧
      (∀ a, (scopeAt base s).protected a → ¬(fullStack s).Contains a → out.mem.cells a = s.mem.cells a) ∧
      ∀ e ∈ inputEvents s, ∀ a ∈ e, Crypto.Baseline.CallAccess (scopeAt base s) (Crypto.RISCV64.memoryEvent a) := by
  have input := context.memory
  obtain ⟨n,out,run,view,system,agreement,next,mark,access⟩ :=
    retire_input_marker_ambient (tick := tick) pc align context.wrapper context.wrapper
      (BorrowAgreement.refl _ _) (entry_argument_view input).write_window (entry_point_window input)
      input.stackValid context.wrapperValid context.wrapperApart input.point.valid context.ram context.board context.state
  have ⟨stack,point,destination,saved,localFrame⟩ := input_ambient_facts input.stackValid agreement
  have frame (a : Addr) (held : (scopeAt base s).protected a) (outside : ¬(fullStack s).Contains a) : out.mem.cells a = s.mem.cells a := by
    apply localFrame a held
    intro inside
    rw [saved_slice] at inside
    exact outside (slice_inside _ _ _ input.stackValid (by simp [fullStack]) (by decide) a inside)
  have memory : FieldCallerMemory base s out :=
    (entry_argument_view input).transport
      (by simpa [Crypto.RISCV64.reg_put] using stack)
      (by simpa [Crypto.RISCV64.reg_put] using point)
      (fun p hp old => run.read_byte p hp old)
      (fun p hp old => (run.write_byte p (.inr (.inl hp))).trans old)
  have wrapper := code_from_frame frame context.wrapper context.wrapperValid (fun j _ hj => by
    have held := Crypto.ARM64.Imported.caller_region_contains_offset (wrapperRegion base) context.wrapperValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inl held)))))) context.wrapperApart
  have product := code_from_frame frame context.productCode context.product.codeValid (fun j _ hj => by
    have held := Crypto.ARM64.Imported.caller_region_contains_offset
      (Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (productAnchor base s).pc) context.product.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inl held))))))) context.product.codeApart
  have sum := code_from_frame frame context.sumCode context.sum.codeValid (fun j _ hj => by
    have held := Crypto.ARM64.Imported.caller_region_contains_offset
      (Crypto.BlsFpAdd.RISCV64.Standard.codeRegion (sumBase base)) context.sum.codeValid j hj
    exact .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl held))))))))) context.sum.codeApart
  obtain ⟨gp,tp⟩ := input_ambient_platform agreement
  refine ⟨n,out,run,?_,system,next,destination,gp,tp,mark,frame,access⟩
  exact ⟨memory,saved,wrapper,context.wrapperValid,context.wrapperApart,product,
    context.product.after_cells frame product,sum,context.sum.after_cells frame sum,
    context.ram,context.board.of_system system,view⟩

#print axioms EntryContext.retire

end Crypto.BlsG1InSubgroup.RISCV64
