import Proofs.BlsPsi.RISCVHead

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.Keccak256 (byteLength)

structure Context {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  mapped : Mapped base c.cpu s
  permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  permission : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  constant : ∀ p, constantMember base c.cpu p → s.mem.cells p = c.cpu.mem.cells p

theorem Context.initial {base : Addr} (c : Invocation base) : Context c c.cpu :=
  ⟨c.mapped,fun _ => rfl,fun _ grant => grant,fun _ _ => rfl⟩

theorem Context.authority {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s) :
    ScopedPermissions (scope base c.cpu) s.mem :=
  c.permissions.preserved ctx.permissions

theorem Context.canRead {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (grant : c.cpu.mem.canRead p 1 = true) : s.mem.canRead p 1 = true := by
  have held : (Access.read p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using grant
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using ctx.permission (.read p .byte) held

theorem Context.canWrite {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (grant : c.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
  have held : (Access.write p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using grant
  simpa [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one] using ctx.permission (.write p .byte) held

private theorem Context.step {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (op : Op) (granted : (op.accesses s).all (Access.permitted s.mem) = true) : Context c (op.step s) := by
  have perms := op.permissions s
  have executable (p : Addr) (n : Nat) : (op.step s).mem.canExec p n = s.mem.canExec p n := by
    simp only [Arm64.Memory.canExec,allPerm_eq_of_perm perms (·.x)]
  refine ⟨⟨?_,?_,?_⟩,fun p => (perms p).trans (ctx.permissions p),
    fun a grant => Op.permitted_after op s a (ctx.permission a grant),?_⟩
  · intro i offset fits
    let p := i.address c.cpu base+BitVec.ofNat 64 offset
    have x : (s.mem.perm p).x = true := (allPerm_true_iff _ _ _ _).mp
      (ctx.mapped.grants i).executable offset fits
    have same := op.protected_cell s p granted (by simp [x])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ same)).trans (ctx.mapped.loaded i offset fits)
  · intro i
    exact ⟨(ctx.mapped.grants i).align,(executable _ _).trans (ctx.mapped.grants i).executable⟩
  · intro i
    let old := ctx.mapped.sail i
    exact ⟨old.window,(executable _ _).trans old.executable,old.packed⟩
  · intro p held
    have cannotWrite : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases w : (s.mem.perm p).w && !(s.mem.perm p).x
      · rfl
      · exact False.elim (c.separated p (ctx.authority.write p w) (.inr (.inl held)))
    exact (op.protected_cell s p granted cannotWrite).trans (ctx.constant p held)

theorem Context.advance {base atCode : Addr} {c : Invocation base} {s t : CPU} {bytes : List (Array UInt8)}
    {events : List (List Access)} (ctx : Context c s) (path : Replay bytes atCode s events t) : Context c t := by
  induction path with
  | nil => exact ctx
  | step _ granted _ ih => exact ih (ctx.step _ granted)

end Crypto.BlsPsi.RISCV64
