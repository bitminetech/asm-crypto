import Proofs.HKDFSHA256.RISCV64ExpandBlockCode
import Proofs.HKDFSHA256.RISCV64ExpandKey
import Proofs.HMACSHA256.RISCV64FinishResources

namespace Crypto.HKDFSHA256.RISCV64

open Crypto.RISCV64 Crypto.Baseline Crypto.Reference
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice
  stackRegion_aligned frame_base_end)
open Crypto.HMACSHA256.RISCV64 (routineAddress finish shaAddress ProgramExecution FinishResources
  finishWorkspace finishInput finishKey finishOutput setPC_reg)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

structure FinishArguments (base : Addr) (s ready : CPU) (b : ExpandBuffers) : Prop where
  source : (finishCallState base ready).reg 10#5 = b.scratch.base + 8#64
  keyPtr : (finishCallState base ready).reg 11#5 = localStack s
  digest : (finishCallState base ready).reg 12#5 = localStack s + 64#64
  sp : (finishCallState base ready).reg 2#5 = localStack s
  link : (finishCallState base ready).reg 1#5 = routineAddress base expand + 0x182#64
  memory : (finishCallState base ready).mem = ready.mem

theorem make_finish_arguments {base s ready b}
    (pc : ready.pc = routineAddress base expand + 0x176#64)
    (sp : ready.reg 2#5 = localStack s) (scratch : ready.reg 19#5 = b.scratch.base) :
    FinishArguments base s ready b := by
  have sp' : ready.reg 2 = localStack s := sp
  have scratch' : ready.reg 19 = b.scratch.base := scratch
  constructor <;> simp (config := {decide := true}) only [finishCallState, setPC_reg, reg_put,
    if_false, if_true, sp, sp', scratch', pc, BitVec.add_assoc] <;> rfl

theorem ExpandCall.finish_grants {base s b prk info length} (c : ExpandCall base s b prk info length)
    {ready : CPU} {events} (prior : ProgramExecution base s events (finishCallState base ready))
    (args : FinishArguments base s ready b) :
    FinishResources base ((finishCallState base ready).put 2#5
      ((finishCallState base ready).reg 2#5 - 240#64)) (b.scratch.bytes - 8) := by
  let called := finishCallState base ready
  let inner := called.put 2#5 (called.reg 2#5 - 240#64)
  let capacity := b.scratch.bytes - 8
  let input := regionSlice b.scratch 8 capacity
  let keyPart := regionSlice b.stack 720 64
  let digest := regionSlice b.stack 784 32
  let work := regionSlice b.stack 0 720
  have scratchMin := c.data.scratchMin
  have stackSize : b.stack.bytes = 928 := congrArg Region.bytes c.stack_eq
  have innerSP : inner.reg 2#5 = localStack s - 240#64 := by
    simp (config := {decide := true}) only [inner, reg_put, if_false, if_true, called, args.sp]
  have align : (localStack s).toNat % 16 = 0 :=
    stackRegion_aligned _ 208 c.stackAligned (by decide) (c.stackAvailable.trans' (by decide))
  have available := c.local_below
  have stackEnd := frame_base_end (localStack s) 240 (by omega)
  change (localStack s - 240#64).toNat + 240 = (localStack s).toNat at stackEnd
  have inputEq : finishInput inner capacity = input := by
    simp (config := {decide := true}) only [finishInput, inner, reg_put, if_false, called, args.source, input, regionSlice]
  have keyEq : finishKey inner = keyPart := by
    simp (config := {decide := true}) only [finishKey, inner, reg_put, if_false, called, args.keyPtr, keyPart]
    simpa only [BitVec.add_zero] using (c.local_region 0 64).symm
  have digestEq : finishOutput inner = digest := by
    simp (config := {decide := true}) only [finishOutput, inner, reg_put, if_false, called, args.digest, digest]
    exact (c.local_region 64 32).symm
  have workEq : finishWorkspace inner = work := by
    unfold finishWorkspace work
    rw [innerSP, localStack, c.stack_eq, stackRegion_slice _ 928 0 720 (by decide), BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have scratchInside (p : Addr) (on : input.Contains p) : b.scratch.Contains p :=
    regionSlice_inside _ _ _ c.valid.scratch (by dsimp [capacity]; omega) p on
  have workIn (p : Addr) (on : (finishWorkspace inner).Contains p) : b.stack.Contains p :=
    c.stack_slice_inside 0 720 (by decide) p (by rwa [workEq] at on)
  have digestIn (p : Addr) (on : (finishOutput inner).Contains p) : b.stack.Contains p :=
    c.stack_slice_inside 784 32 (by decide) p (by rwa [digestEq] at on)
  have memory : inner.mem = called.mem := rfl
  have scratchRead (p : Addr) (on : b.scratch.Contains p) : called.mem.canRead p 1 = true := by
    obtain ⟨i, atAddr⟩ := Crypto.ARM64.Imported.disclosure_region_offset b.scratch p on
    have inside : InRegion b.scratch.base b.scratch.bytes p .byte :=
      ⟨i.val, by change i.val + 1 ≤ b.scratch.bytes; have := i.isLt; omega, Nat.mod_one _, atAddr⟩
    exact inside.readable ((prior.permissions _ _).2 c.scratchRead)
  refine {
    available := by rw [innerSP]; omega
    aligned := by rw [innerSP]; omega
    inputAligned := by
      change (inner.reg 10#5).toNat % 8 = 0
      have source : inner.reg 10#5 = b.scratch.base + 8#64 := by
        simp (config := {decide := true}) only [inner, reg_put, if_false, called, args.source]
      rw [source, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.scratchAligned]
      decide
    outputAligned := by
      have address : inner.reg 12#5 = localStack s + 64#64 := by
        simp (config := {decide := true}) only [inner, reg_put, if_false, called, args.digest]
      rw [address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.local_alignment]
      decide
    stackValid := by rw [workEq]; exact regionSlice_valid _ _ _ c.valid.stack (by omega)
    inputValid := by rw [inputEq]; exact regionSlice_valid _ _ _ c.valid.scratch (by dsimp [capacity]; omega)
    keyValid := by rw [keyEq]; exact regionSlice_valid _ _ _ c.valid.stack (by omega)
    outputValid := by rw [digestEq]; exact regionSlice_valid _ _ _ c.valid.stack (by omega)
    stackInput := fun p h => c.valid.stackScratch p ⟨workIn p h.1, scratchInside p (inputEq ▸ h.2)⟩
    stackKey := by rw [workEq, keyEq]; exact regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (by omega)
    stackOutput := by rw [workEq, digestEq]; exact regionSlices_disjoint _ _ _ _ _ c.valid.stack (by decide) (by omega)
    stackCode := fun p h => c.stack_sha_away p ⟨workIn p h.1, h.2⟩
    outputCode := fun p h => c.stack_sha_away p ⟨digestIn p h.1, h.2⟩
    outputInput := fun p h => c.valid.stackScratch p ⟨digestIn p h.1, scratchInside p (inputEq ▸ h.2)⟩
    inputRead := fun p h => scratchRead p (scratchInside p (inputEq ▸ h))
    stackRead := fun p h => (prior.permissions _ _).2 (c.stackRead p (workIn p h))
    stackWrite := fun p h => ((prior.permissions _ _).1).trans (c.stackWrite p (workIn p h))
    outputWrite := fun p h => ((prior.permissions _ _).1).trans (c.stackWrite p (digestIn p h)) }

end Crypto.HKDFSHA256.RISCV64
