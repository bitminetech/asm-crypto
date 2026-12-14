import Proofs.BlsFp2Sqrt.RISCVCallState

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr Access CPU)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure Context {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  mapped : Mapped base s
  permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  permitted : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  constants : ∀ p, RISCV64.constants base p → s.mem.cells p = c.cpu.mem.cells p

theorem Context.initial {base : Addr} (c : Invocation base) : Context c c.cpu :=
  ⟨Mapped.initial c, fun _ => rfl, fun _ r => r, fun _ _ => rfl⟩

theorem Context.canRead {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (grant : c.cpu.mem.canRead p 1 = true) : s.mem.canRead p 1 = true := by
  have rights : (Access.read p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using grant
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.permitted (.read p .byte) rights

theorem Context.canWrite {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (grant : c.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
  have rights : (Access.write p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using grant
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.permitted (.write p .byte) rights

theorem Context.scopePermissions {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    UnderScope c s := c.permissions.preserved ctx.permissions

theorem Context.placement {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) (i : Image) :
    ChunkCodePlacement (codeBytes i) (codeBase base i) s.mem :=
  ⟨(c.placed i).window, ctx.mapped.executable i, (c.placed i).packed⟩

private theorem readonly_constant {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (p : Addr) (held : constants base p) : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
  cases h : (s.mem.perm p).w && !(s.mem.perm p).x
  · rfl
  · exact (c.separated p (ctx.scopePermissions.write p h) (.inr (.inl held))).elim

theorem Context.advance {base address : Addr} {c : Invocation base} {bytes : List (Array UInt8)}
    {s t : CPU} {events : List (List Access)} (ctx : Context c s)
    (path : Replay bytes address s events t) : Context c t := by
  induction path with
  | nil => exact ctx
  | @step s t op events _ grants _ ih =>
    exact ih ⟨ctx.mapped.step op grants, fun p => (op.permissions s p).trans (ctx.permissions p),
      fun a rights => op.permitted_after s a (ctx.permitted a rights),
      fun p holds => (op.protected_cell s p grants (readonly_constant ctx p holds)).trans (ctx.constants p holds)⟩

theorem Context.inverse_exponent {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    (readLimbs s.mem (inverseExponent base).base).value = Crypto.BlsFpNeg.modulus - 2 := by
  have same : ReadSame s.mem c.cpu.mem (inverseExponent base) := fun p h => ctx.constants p (.inr (.inr (.inl h)))
  rw [same.limbs c.inverseLiteral.extent (by change 48 ≤ 48; decide)]
  exact c.inversePower

theorem Context.one {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    (readLimbs s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne := by
  have same : ReadSame s.mem c.cpu.mem (oneArea base) := fun p h => ctx.constants p (.inr (.inr (.inr (.inl h))))
  rw [same.limbs c.one.extent (by change 48 ≤ 48; decide)]
  exact c.oneValue

theorem Context.pool {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    readLimbs s.mem (poolArea base).base = Crypto.BlsFpNeg.modulusWords := by
  have same : ReadSame s.mem c.cpu.mem (poolArea base) := fun p h => ctx.constants p (.inr (.inr (.inr (.inr (.inl h)))))
  exact (same.limbs c.pool.extent (by change 48 ≤ 56; decide)).trans c.modulusValue

theorem Context.inverse {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    s.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse := by
  have same : ReadSame s.mem c.cpu.mem (poolArea base) := fun p h => ctx.constants p (.inr (.inr (.inr (.inr (.inl h)))))
  exact (same.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.inverseValue

theorem Context.direct_modulus {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    readLimbs s.mem (directPool base).base = Crypto.BlsFpNeg.modulusWords := by
  have same : ReadSame s.mem c.cpu.mem (directPool base) := fun p h => ctx.constants p (.inr (.inr (.inr (.inr (.inr h)))))
  exact (same.limbs c.direct.extent (by change 48 ≤ 48; decide)).trans c.directModulus

theorem stack_end {base : Addr} (c : Invocation base) :
    (workArea c.cpu).base.toNat + 304 = (c.cpu.reg 2).toNat := by
  rw [work_address]
  exact frame_base_end _ _ (by have := c.stackAvailable; omega)

theorem work_aligned {base : Addr} (c : Invocation base) :
    (workArea c.cpu).base.toNat % 16 = 0 := by
  have := stack_end c
  have := c.stackAligned
  omega

theorem child_inside {base : Addr} (c : Invocation base) (p : Addr) (held : (childFrame c.cpu).Contains p) :
    (frame c.cpu).Contains p := regionSlice_inside _ _ _ (frame_valid c)
      (by change 0 + 1120 ≤ 1424; decide) p held

theorem child_ram {base : Addr} (c : Invocation base) :
    Crypto.RISCV64.SailPort.RAMWindow (childFrame c.cpu).base 1120 := by
  change Crypto.RISCV64.SailPort.RAMWindow ((frame c.cpu).base + 0#64) 1120
  rw [BitVec.add_zero]
  exact c.stackRAM.prefix (by decide)

end Crypto.BlsFp2Sqrt.RISCV64
