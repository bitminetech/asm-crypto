import Proofs.BlsFp2NegLegacy.Lanes
import Proofs.BlsFp2NegLegacy.X86Phase

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
namespace Crypto.BlsFp2NegLegacy.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp2Add.ARM64 (fieldRegion readCoefficients)
open Crypto.BlsFp2Neg.X86_64 (argOffset)

/-- Both scalar calls, for either displacement of the scalar routine. -/
theorem body_effect (adx : Bool) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 20#64) (target : canonical (callee adx base) = true)
    (back : ∀ high, canonical (resume high base) = true)
    (h : Layout (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbp) (s.regs.get .rbx) (pool adx base))
    (linkValid : (link s).Valid)
    (linkInput : (link s).Disjoint (fieldRegion (s.regs.get .rbp)))
    (linkOutput : (link s).Disjoint (fieldRegion (s.regs.get .rbx)))
    (linkTmp : (link s).Disjoint (block (s.regs.get .rsp)))
    (linkPool : (link s).Disjoint (block (pool adx base))) :
    Preconditions adx false base (s.regs.get .rbp + 48#64) s ∧
    Preconditions adx true base (s.regs.get .rbx) (returned adx false s) ∧
    let out := returned adx true (returned adx false s)
    (readCoefficients (byteView out.mem) (s.regs.get .rbx)).values =
      BlsFp2Neg.reference (readCoefficients (byteView s.mem) (s.regs.get .rbp)).bytes := by
  have low : Preconditions adx false base (s.regs.get .rbp + 48#64) s := by
    refine ⟨live, pc, target, back false, h.scratch, ?_, lane_valid h.input true,
      h.constants, linkValid, ?_, lane_apart h.input h.scratchInput true, h.scratchTable,
      lane_apart h.input linkInput true, linkTmp, linkPool, ?_, ?_, h.pool, ?_⟩
    · simp only [operand, show argOffset false = 0#64 from rfl, BitVec.add_zero]
      exact lane_valid h.input false
    · simp only [operand, show argOffset false = 0#64 from rfl, BitVec.add_zero]
      exact lane_apart h.input h.scratchInput false
    · simp only [result, show argOffset false = 0#64 from rfl, BitVec.add_zero]
      exact lane_apart h.output linkOutput false
    · simp only [result, show argOffset false = 0#64 from rfl, BitVec.add_zero]
      exact lane_valid h.output false
    · simp only [operand, show argOffset false = 0#64 from rfl, BitVec.add_zero]
      exact h.bound.1
  have table : Preconditions adx false base (pool adx base) s :=
    {low with otherValid := h.constants, scratchOther := h.scratchTable, linkOther := linkPool}
  obtain ⟨first, running, cursor, stack, dst, src, _⟩ := phase_effect adx false _ _ s low
  have constants := (phase_effect adx false _ _ s table).1
  simp only [operand, result, show argOffset false = 0#64 from rfl, BitVec.add_zero] at first constants
  have slot : link (returned adx false s) = link s := by unfold link; rw [stack]
  have high : Preconditions adx true base (s.regs.get .rbx) (returned adx false s) := by
    refine ⟨running, cursor, target, back true, ?_, ?_, lane_valid h.output false,
      h.constants, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.constant constants, ?_⟩
    · rw [stack]; exact h.scratch
    · rw [operand, src]; exact lane_valid h.input true
    · rw [slot]; exact linkValid
    · rw [operand, src, stack]; exact lane_apart h.input h.scratchInput true
    · rw [stack]; exact lane_apart h.output h.scratchOutput false
    · rw [stack]; exact h.scratchTable
    · rw [slot]; exact lane_apart h.output linkOutput false
    · rw [slot, stack]; exact linkTmp
    · rw [slot]; exact linkPool
    · rw [slot, result, dst]; exact lane_apart h.output linkOutput true
    · rw [result, dst]; exact lane_valid h.output true
    · rw [operand, src]; exact h.upper first
  have last := (phase_effect adx true _ _ _ high).1
  rw [operand, result, stack, src, dst] at last
  exact ⟨low, high, reference_result h.output h.input h.overlap h.bound first last⟩

theorem body_result (adx : Bool) (s : Cpu) (base : Val) (live : s.ms = none)
    (pc : s.rip = base + 20#64) (target : canonical (callee adx base) = true)
    (back : ∀ high, canonical (resume high base) = true)
    (h : Layout (byteView s.mem) (s.regs.get .rsp) (s.regs.get .rbp) (s.regs.get .rbx) (pool adx base))
    (linkValid : (link s).Valid)
    (linkInput : (link s).Disjoint (fieldRegion (s.regs.get .rbp)))
    (linkOutput : (link s).Disjoint (fieldRegion (s.regs.get .rbx)))
    (linkTmp : (link s).Disjoint (block (s.regs.get .rsp)))
    (linkPool : (link s).Disjoint (block (pool adx base))) :
    let out := returned adx true (returned adx false s)
    (readCoefficients (byteView out.mem) (s.regs.get .rbx)).values =
      BlsFp2Neg.reference (readCoefficients (byteView s.mem) (s.regs.get .rbp)).bytes :=
  (body_effect adx s base live pc target back h linkValid linkInput linkOutput linkTmp linkPool).2.2

end Crypto.BlsFp2NegLegacy.X86_64
