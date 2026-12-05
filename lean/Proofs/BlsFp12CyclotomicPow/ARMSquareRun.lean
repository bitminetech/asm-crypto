import Proofs.BlsFp12CyclotomicPow.ARMSquare

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (values element toFp12 fromFp12)
open Crypto.BlsFp12Mul.ARM64 (view view_mem view_reg readFp6_view)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.BlsFp12CyclotomicSquare (InSubgroup)
open EthLib.Cryptography.Bls (Fp12)

theorem element_view (scope : BorrowScope) (s : Arm64.State) (p : Word) :
    element (view scope s).mem p = element s.mem p := by
  simp only [element, view_mem, readFp6_view]

theorem values_view (scope : BorrowScope) (s : Arm64.State) (p : Word) :
    values (view scope s).mem p = values s.mem p := by
  simp only [values, view_mem, readFp6_view]

structure PlatformFrame (s out : Arm64.State) : Prop where
  register : out.readReg64 .x18 = s.readReg64 .x18
  vectors : out.vregs = s.vregs
  fpsr : out.fpsr = s.fpsr
  thread : out.tpidrEl0 = s.tpidrEl0

theorem PlatformFrame.trans {s t out : Arm64.State} (head : PlatformFrame s t) (tail : PlatformFrame t out) :
    PlatformFrame s out :=
  ⟨tail.register.trans head.register, tail.vectors.trans head.vectors,
    tail.fpsr.trans head.fpsr, tail.thread.trans head.thread⟩

theorem platform_of_frame {s : Arm64.State} {ops : List Arm64.Instr}
    (keep : Nat → Bool) (tracked : keep 18 = true)
    (safe : ops.all (Crypto.AES128CTR.ARM64.preservesRegisters keep) = true) :
    PlatformFrame s (runDecoded ops s) :=
  let frame := Crypto.AES128CTR.ARM64.decoded_register_frame keep ops s safe
  ⟨frame.regs 18#5 tracked, frame.vectors, frame.fpsr, frame.threadPointer⟩

structure CallReturn (s out : Arm64.State) : Prop where
  pc : out.pc = s.readReg64 .lr
  sp : out.sp = s.sp
  live : out.status = .Running
  registers : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  platform : out.readReg64 .x18 = s.readReg64 .x18 ∧ out.vregs = s.vregs ∧
    out.fpsr = s.fpsr ∧ out.tpidrEl0 = s.tpidrEl0

def SavesFrame {base : Word} (c : Invocation base) (s out : Arm64.State) : Prop :=
  ∀ p, (saveArea c.cpu).Contains p → out.mem.cells p = s.mem.cells p

theorem SavesFrame.trans {base : Word} {c : Invocation base} {s t out : Arm64.State}
    (one : SavesFrame c s t) (two : SavesFrame c t out) : SavesFrame c s out :=
  fun p inside => (two p inside).trans (one p inside)

theorem SavesFrame.of_memory {base : Word} {c : Invocation base} {s out : Arm64.State}
    (eq : out.mem = s.mem) : SavesFrame c s out :=
  fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) eq

attribute [local irreducible] square_invocation

theorem run_square {base : Word} (c : Invocation base) {s : Arm64.State}
    (ctx : Context c s) (ready : SquareReady c s) (a : Fp12)
    (acc : values s.mem (resultRegion c.cpu).base = fromFp12 a) (subgroup : InSubgroup a) :
    ∃ out events, LinkedExecution base s events out ∧ CallReturn s out ∧ SavesFrame c s out ∧
      values out.mem (resultRegion c.cpu).base = fromFp12 a.cyclotomicSquare ∧
      ∃ child : BlsFp12CyclotomicSquare.ARM64.Invocation (squareBase base), ∃ childOut,
        child.cpu = view (BlsFp12CyclotomicSquare.ARM64.parameters (squareBase base) s) s ∧
        BlsFp12CyclotomicSquare.ARM64.Transcript (squareBase base) child.cpu childOut events := by
  let scope := BlsFp12CyclotomicSquare.ARM64.parameters (squareBase base) s
  let child := square_invocation c ctx ready (values_canonical _ _ a acc)
  let l := BlsFp12CyclotomicSquare.ARM64.layout child.cpu
  have declared : child.cpu = view scope s := square_invocation_cpu c ctx ready _
  have lhs : l.input = (resultRegion c.cpu).base := by change (BlsFp12CyclotomicSquare.ARM64.layout child.cpu).input = _; rw [declared]; exact ready.src
  have dst : l.result = (resultRegion c.cpu).base := by change (BlsFp12CyclotomicSquare.ARM64.layout child.cpu).result = _; rw [declared]; exact ready.dst
  have input : BlsFp12CyclotomicSquare.ARM64.entryValue l child.cpu.mem = a := by
    rw [square_entry, lhs, declared, element_view]
    exact values_recover _ _ a acc
  have aligned : (squareBase base).toNat % 4 = 0 :=
    (codeLoaded_iff.mp (ctx.code (.square .wrapper))).1
  obtain ⟨native, events, path, result, trace⟩ := BlsFp12CyclotomicSquare.ARM64.serial child aligned
    (by rw [input]; exact subgroup)
  obtain ⟨out, fullPath, eq, frame⟩ := restore_path (lift_square path) s declared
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
    · have region : (BlsFp12CyclotomicSquare.ARM64.layout s).resultRegion = resultRegion c.cpu :=
        congrArg (fun q => Region.mk q 576) ready.dst
      exact c.stackResult p ⟨BlsFp12Conjugate.slice_inside _ 2496 96 c.stackValid (by change _ ≤ 2592; decide) (by decide) p hit, region ▸ resultHit⟩
    · have layoutStack : BlsFp12CyclotomicSquare.ARM64.stack s =
          BlsFp12Conjugate.slice (stack c.cpu) 1248 1248 := by
        unfold BlsFp12CyclotomicSquare.ARM64.stack
        rw [ready.stack, save_base]
        apply congrArg (fun q => Region.mk q 1248)
        change c.cpu.sp - 96#64 - 1248#64 = c.cpu.sp - 2592#64 + 1248#64
        bv_omega
      exact BlsFp12Conjugate.slices_disjoint _ 1248 1248 2496 96 c.stackValid
        (by decide) (by change _ ≤ 2592; decide) (by decide) (by decide) p ⟨layoutStack ▸ stackHit, hit⟩
  have val := square_values l native.mem
    (BlsFp12CyclotomicSquare.reference (BlsFp12CyclotomicSquare.ARM64.entryValue l child.cpu.mem)) result.value
  have reference : BlsFp12CyclotomicSquare.reference a = a.cyclotomicSquare :=
    (BlsFp12CyclotomicSquare.ethlib_cyclotomic_square_correct a subgroup).symm
  rw [dst, input, eq, values_view, reference] at val
  exact ⟨out, events, fullPath, returned, spill, val, child, native, declared, trace⟩

end Crypto.BlsFp12CyclotomicPow.ARM64
