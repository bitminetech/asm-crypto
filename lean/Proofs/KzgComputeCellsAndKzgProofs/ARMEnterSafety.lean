import Proofs.KzgComputeCellsAndKzgProofs.ARMEnterTrace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
namespace Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64

variable {rom : Crypto.Baseline.Region → Prop}
open Crypto.Kzg.ComputeCells (Delegated stack_child stack_separate)

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent caller_region_contains_offset
  caller_region_write caller_region_read caller_outside_delta runDecoded)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (view code_view restrict_byte_write)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem writeWords_outside read64_eq_of_cells writeWords_canRead)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)

namespace Invocation
variable {base : Word} {s : State} {n : Nat} (c : Invocation rom base s n)
include c

theorem wrapper_fixed (i : Nat) (fit : i < 192) :
    (scope rom base s n).shared (base + BitVec.ofNat 64 i) :=
  .inr (.inr ⟨codeRegion base,.inl rfl,caller_region_contains_offset _
    (c.mapping.constantsValid _ (.inl rfl)) i fit⟩)

theorem header_held (i : Nat) (fit : i < 8) :
    (scope rom base s n).protected (s.readReg64 .x2 + BitVec.ofNat 64 i) :=
  .inr (.inr (.inl (c.mapping.header_inside _ (caller_region_contains_offset _ c.header_valid i fit))))

theorem view_size :
    let u := view (scope rom base s n) s
    ((frameMem u 96).read64 (u.readReg64 .x2)).toNat = n := by
  intro u
  have eq : (frameMem u 96).read64 (u.readReg64 .x2) = u.mem.read64 (u.readReg64 .x2) := by
    apply read64_eq_of_cells
    intro i
    have away := caller_outside_delta _ c.local_valid _ (fun st =>
      c.mapping.stackStorage _ ⟨c.local_inside _ st,
        c.mapping.header_inside _ (caller_region_contains_offset _ c.header_valid i.val i.isLt)⟩)
    exact writeWords_outside _ _ _ _ _ away
  rw [eq]
  change ((restrictMem (scope rom base s n) s.mem).read64 (s.readReg64 .x2)).toNat = _
  rw [restricted_read64,c.header]

theorem first_access :
    ∀ e ∈ decodedEvents (enterCode ++ [capacityBranch]) s,
      CallAccess (scope rom base s n) (observedAccessEvent e) := by
  let small := view (scope rom base s n) s
  have clipped := restricted_scope (scope rom base s n) s.mem
  have permissions : Crypto.HMACSHA256.ARM64.ScopedPermissions (scope rom base s n) small.mem :=
    ⟨clipped.read,clipped.exec,clipped.write⟩
  have stores : SaveGrants small := by
    refine ⟨c.saves.aligned,c.saves.saveAligned,?_⟩
    intro i
    exact caller_region_write (restrictMem (scope rom base s n) s.mem) _ c.local_valid
      (fun p hit => restrict_byte_write (sc := scope rom base s n) (.inl (c.local_inside p hit))
        (c.writable p (.inl (c.local_inside p hit))))
      (8 * i.val) 8 (by change 8 * i.val + 8 ≤ 96;have := i.isLt;omega)
  have image : (imageAt base .wrapper).CodeLoaded small.mem :=
    code_view c.image.wrapper (fun i hi => .inl (c.wrapper_fixed i hi))
  have read : (frameMem small 96).canRead (small.readReg64 .x2) 8 = true := by
    rw [frameMem,writeWords_canRead]
    change (restrictMem (scope rom base s n) s.mem).canRead (s.readReg64 .x2) 8 = true
    rw [restricted_read c.header_held]
    have ok := caller_region_read _ _ c.header_valid (fun p hit =>
      c.readable p (.inr (.inr (.inl (c.mapping.header_inside p hit))))) 0 8 (by exact Nat.le_refl 8)
    simpa [buffers,Buffers.header] using ok
  have access := (first_path (s := small) c.pc image c.live stores read).borrowed_accesses permissions
  rw [enter_trace small stores read,enter_effect small stores read] at access
  have amount : ((frameMem small 96).read64 (small.readReg64 .x2)).toNat = n := c.view_size
  rw [amount] at access
  rw [enter_trace _ c.saves c.read_size,enter_effect _ c.saves c.read_size,c.size]
  simp only [Arm64.State.setPC,small,view] at access ⊢
  exact access

end Invocation
end Crypto.Kzg.ComputeCellsAndKzgProofs.ARM64
