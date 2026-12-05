import Proofs.BlsFp12CyclotomicPow.ARMMultiply

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values element toFp12 fromFp12)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg)
open EthLib.Cryptography.Bls (Fp12)
open Crypto.HMACSHA256.ARM64 (savedRegister)

attribute [local irreducible] multiply_invocation

theorem run_multiply {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : MultiplyReady c s) (a : Fp12)
    (acc : values s.mem (resultRegion c.cpu).base = fromFp12 a) :
    ∃ out events, LinkedExecution base s events out ∧ CallReturn s out ∧ SavesFrame c s out ∧
      values out.mem (resultRegion c.cpu).base = fromFp12 (a * toFp12 (element c.cpu.mem (baseRegion c.cpu).base)) ∧
      ∃ child : BlsFp12Mul.ARM64.Invocation (multiplyBase base), ∃ childOut,
        child.cpu = view (BlsFp12Mul.ARM64.parameters (multiplyBase base) s) s ∧
        BlsFp12Mul.ARM64.Transcript (multiplyBase base) child.cpu childOut events := by
  let scope := BlsFp12Mul.ARM64.parameters (multiplyBase base) s
  let child := multiply_invocation c ctx ready (values_canonical _ _ a acc)
  let l := BlsFp12Mul.ARM64.layout child.cpu
  have declared : child.cpu = view scope s := multiply_invocation_cpu c ctx ready _
  have lhs : l.left = (resultRegion c.cpu).base := by change (BlsFp12Mul.ARM64.layout child.cpu).left = _; rw [declared]; exact ready.left
  have rhs : l.right = (baseRegion c.cpu).base := by change (BlsFp12Mul.ARM64.layout child.cpu).right = _; rw [declared]; exact ready.right
  have dst : l.result = (resultRegion c.cpu).base := by change (BlsFp12Mul.ARM64.layout child.cpu).result = _; rw [declared]; exact ready.dst
  have aligned : (multiplyBase base).toNat % 4 = 0 :=
    (codeLoaded_iff.mp (ctx.code (.multiply .wrapper))).1
  obtain ⟨native, events, path, result, trace⟩ := BlsFp12Mul.ARM64.serial child aligned
  obtain ⟨out, fullPath, eq, frame⟩ := restore_path (lift_multiply path) s declared
  have regs (r : Arm64.Reg) : native.readReg64 r = out.readReg64 r :=
    (congrArg (fun t : Arm64.State => t.readReg64 r) eq).trans (view_reg _ _ _)
  have returned : CallReturn s out := by
    have rpc : out.pc = child.cpu.readReg64 .lr :=
      (congrArg Arm64.State.pc eq).symm.trans result.returns
    have rsp : out.sp = child.cpu.sp :=
      (congrArg Arm64.State.sp eq).symm.trans result.stack
    have platform := result.platform
    change native.readReg64 .x18 = child.cpu.readReg64 .x18 ∧ native.vregs = child.cpu.vregs ∧
      native.fpsr = child.cpu.fpsr ∧ native.tpidrEl0 = child.cpu.tpidrEl0 at platform
    rw [declared] at rpc rsp platform
    exact ⟨rpc, rsp,
      (congrArg Arm64.State.status eq).symm.trans result.live,
      fun i => (regs _).symm.trans ((result.saved i).trans
        ((congrArg (fun t : Arm64.State => t.readReg64 (savedRegister i.val)) declared).trans (view_reg _ _ _))),
      (regs .x18).symm.trans platform.1,
      (congrArg Arm64.State.vregs eq).symm.trans platform.2.1,
      (congrArg Arm64.State.fpsr eq).symm.trans platform.2.2.1,
      (congrArg Arm64.State.tpidrEl0 eq).symm.trans platform.2.2.2⟩
  have spill : SavesFrame c s out := by
    intro p hit
    apply frame
    intro touched
    rcases touched with resultHit | stackHit
    · have region : BlsFp12Mul.whole (BlsFp12Mul.ARM64.layout s).result = resultRegion c.cpu :=
        congrArg BlsFp12Mul.whole ready.dst
      exact c.stackResult p ⟨BlsFp12Conjugate.slice_inside _ 2496 96 c.stackValid (by change _ ≤ 2592; decide) (by decide) p hit, region ▸ resultHit⟩
    · have layoutStack : BlsFp12Mul.ARM64.stack s =
          BlsFp12Conjugate.slice (stack c.cpu) 0 2496 := by
        unfold BlsFp12Mul.ARM64.stack
        rw [ready.stack, save_base]
        apply congrArg (fun q => Region.mk q 2496)
        change c.cpu.sp - 96#64 - 2496#64 = c.cpu.sp - 2592#64 + 0#64
        bv_omega
      exact BlsFp12Conjugate.slices_disjoint _ 0 2496 2496 96 c.stackValid
        (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide) p ⟨layoutStack ▸ stackHit, hit⟩
  have val := result.value
  rw [show (BlsFp12Mul.ARM64.layout child.cpu).result = (resultRegion c.cpu).base from dst, eq, values_view] at val
  change values out.mem (resultRegion c.cpu).base =
    fromFp12 (Fp12.mul (toFp12 (element child.cpu.mem l.left)) (toFp12 (element child.cpu.mem l.right))) at val
  rw [lhs, rhs, declared, element_view, element_view, values_recover _ _ a acc, ctx.base_value] at val
  exact ⟨out, events, fullPath, returned, spill, val, child, native, declared, trace⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
