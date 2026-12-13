import Proofs.BlsFp2Inverse.RISCVOperands

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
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
  have owns : (Access.read p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using grant
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.permitted (.read p .byte) owns

theorem Context.canWrite {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (grant : c.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
  have owns : (Access.write p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using grant
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.permitted (.write p .byte) owns

theorem segment_keeps_const {base address : Addr} {c : Invocation base}
    {bytes : List (Array UInt8)} {s t : CPU} {events : List (List Access)}
    (path : Replay bytes address s events t) (permissions : ScopedPermissions c.ambient s.mem)
    (p : Addr) (held : constants base p) : t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step curr dst op rest fetched grants tail ih =>
    have same := op.permissions curr
    have skip : ((curr.mem.perm p).w && !(curr.mem.perm p).x) = false := by
      cases own : (curr.mem.perm p).w && !(curr.mem.perm p).x
      · rfl
      · exact False.elim (c.ambientConstantReadOnly p held (permissions.write p own))
    exact (ih (permissions.preserved same)).trans (op.protected_cell curr p grants skip)

theorem Context.advance {base address : Addr} {c : Invocation base}
    {bytes : List (Array UInt8)} {s t : CPU} {events : List (List Access)}
    (ctx : Context c s) (path : Replay bytes address s events t) : Context c t :=
  ⟨mapped_after path ctx.mapped, fun p => (segment_permissions path p).trans (ctx.permissions p),
    fun a owns => permitted_after path a (ctx.permitted a owns),
    fun p holds => (segment_keeps_const path (c.permissions.preserved ctx.permissions) p holds).trans
      (ctx.constants p holds)⟩

theorem Context.exponent {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    (readLimbs s.mem (exponentArea base).base).value = EthLib.Cryptography.Bls.Fp.modulus - 2 := by
  have same : ReadSame s.mem c.cpu.mem (exponentArea base) := fun p h => ctx.constants p (.inl h)
  rw [same.limbs c.exponent.extent (by change 48 ≤ 48; decide)]
  exact c.exponentMatch

theorem Context.pool {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    readLimbs s.mem (poolArea base).base = Crypto.BlsFpNeg.modulusWords := by
  have same : ReadSame s.mem c.cpu.mem (poolArea base) := fun p h => ctx.constants p (.inr (.inr (.inl h)))
  exact (same.limbs c.pool.extent (by change 48 ≤ 56; decide)).trans c.poolMatch

theorem Context.one {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    (readLimbs s.mem (oneArea base).base).value = Crypto.BlsFpPow.montgomeryOne := by
  have same : ReadSame s.mem c.cpu.mem (oneArea base) := fun p h => ctx.constants p (.inr (.inl h))
  rw [same.limbs c.one.extent (by change 48 ≤ 48; decide)]
  exact c.oneMatch

theorem Context.inverse {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    s.mem.read64 ((poolArea base).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  have same : ReadSame s.mem c.cpu.mem (poolArea base) := fun p h => ctx.constants p (.inr (.inr (.inl h)))
  exact (same.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.inverseMatch

end Crypto.BlsFp2Inverse.RISCV64
