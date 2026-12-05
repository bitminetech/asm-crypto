import Proofs.BlsFp12CyclotomicPow.ARMValues
import Proofs.BlsFp12CyclotomicPow.ARMInvocation
import Proofs.BlsFp12CyclotomicPow.ARMView
import Proofs.BlsFp12Mul.ARMReadability

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.ChaCha20.ARM64 (execute)

structure Context {base : Word} (c : Invocation base) (s : Arm64.State) : Prop where
  code : ∀ i, (Image.program base i).CodeLoaded s.mem
  permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  readable : ∀ p n, c.cpu.mem.canRead p n = true → s.mem.canRead p n = true
  frame : ∀ p, ¬(parameters base c.cpu).exclusive p → s.mem.cells p = c.cpu.mem.cells p

theorem initial_context {base : Word} (c : Invocation base) : Context c c.cpu :=
  ⟨c.placed, fun _ => rfl, fun _ _ h => h, fun _ _ => rfl⟩

theorem Context.scope {base : Word} {c : Invocation base} {s : Arm64.State} (ctx : Context c s) :
    ScopedPermissions (parameters base c.cpu) s.mem :=
  c.permissionScope.transport ctx.permissions

theorem Context.writable {base : Word} {c : Invocation base} {s : Arm64.State} (ctx : Context c s)
    (p : Word) (n : Nat) (h : c.cpu.mem.canWrite p n = true) : s.mem.canWrite p n = true := by
  unfold Arm64.Memory.canWrite at *
  rwa [Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm ctx.permissions]

theorem path_readable {base : Word} {s out : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events out) (p : Word) (n : Nat) (ready : s.mem.canRead p n = true) :
    out.mem.canRead p n = true := by
  induction path with
  | nil => exact ready
  | @step curr final op routine obs allowed running declared fetched tail ih =>
    apply ih
    cases allowed with
    | localStep admitted => exact BlsFp12Mul.ARM64.local_readable _ admitted curr p n ready
    | call => exact ready
    | pure effects => simpa only [effects.keepsMemory] using ready

theorem Context.advance {base : Word} {c : Invocation base} {s out : Arm64.State} {events : List InstructionObservation}
    (ctx : Context c s) (path : LinkedExecution base s events out) : Context c out :=
  ⟨fun i => path.keeps_code (ctx.code i), fun p => (path.keeps_permissions p).trans (ctx.permissions p),
    fun p n h => path_readable path p n (ctx.readable _ _ h),
    fun p away => (path_frame path ctx.scope p away).trans (ctx.frame p away)⟩

theorem Context.constants {base : Word} {c : Invocation base} {s : Arm64.State} (ctx : Context c s)
    (i : Constant) (p : Word) (inside : (constantRegion base i).Contains p) :
    s.mem.cells p = c.cpu.mem.cells p :=
  ctx.frame p (fun hit => hit.elim (fun dst => c.resultConstants i p ⟨dst, inside⟩)
    (fun stk => c.stackConstants i p ⟨stk, inside⟩))

theorem Context.exponent_value {base : Word} {c : Invocation base} {s : Arm64.State} (ctx : Context c s)
    (initialWrites : ∀ p, (exponentRegion c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p) :
    s.mem.read64 (exponentRegion c.cpu).base = exponent c.cpu := by
  apply read64_eq_of_cells _
  intro i
  exact initialWrites _ (caller_region_contains_offset _ c.exponentValid _ i.isLt)

theorem Context.base_value {base : Word} {c : Invocation base} {s : Arm64.State} (ctx : Context c s) :
    BlsFp12Mul.element s.mem (baseRegion c.cpu).base =
      BlsFp12Mul.element c.cpu.mem (baseRegion c.cpu).base :=
  element_agree c.baseValid (fun p inside => ctx.frame p (fun hit =>
    hit.elim (fun dst => c.resultBase p ⟨dst, inside⟩) (fun stk => c.stackBase p ⟨stk, inside⟩)))

end Crypto.BlsFp12CyclotomicPow.ARM64
