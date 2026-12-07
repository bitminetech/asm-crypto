import Proofs.BlsPsi.RISCVFinite
import Proofs.BlsFp2Inverse.RISCVInverseSchedule

set_option maxRecDepth 17000
set_option maxHeartbeats 7000000


namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsPsi2 (finiteMask)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

private theorem replay_perm {bytes : List (Array UInt8)} {base : Addr} {s t : CPU} {events}
    (path : Replay bytes base s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih.trans (Crypto.AES128CTR.RISCV64.Op.permissions _ _ p)

private theorem invert_perm {base : Addr} {c : Crypto.BlsFpInverse.RISCV64.Invocation base} {t : CPU} {events}
    (path : Crypto.BlsFpInverse.RISCV64.Native c events t) (p : Addr) :
    t.mem.perm p = c.cpu.mem.perm p := by
  cases path with
  | call _ power _ tail =>
    exact (Crypto.BlsFpPow.RISCV64.Replay.keeps_perm tail p).trans
      ((power.perm p).trans (Crypto.BlsFpInverse.RISCV64.prelude_permissions c.cpu p))

private theorem quadratic_perm {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | empty => rfl
  | segment _ _ path => exact replay_perm path p
  | inverse _ _ path => exact invert_perm path p
  | append _ _ former latter => exact latter.trans former

private theorem affine_perm {base : Addr} {c : Crypto.BlsG2Affine.RISCV64.Invocation base} {s t : CPU} {events}
    (path : Crypto.BlsG2Affine.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | segment _ _ path => exact replay_perm path p
  | inverse _ _ _ _ path => exact quadratic_perm path p
  | append _ _ former latter => exact latter.trans former

private theorem quadratic_access {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base} {s t : CPU} {events}
    (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | empty => exact allowed
  | segment _ _ path => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after path a allowed
  | inverse _ _ path => exact Crypto.BlsFpInverse.RISCV64.native_preserves_access path a allowed
  | append _ _ first last => exact last (first allowed)

private theorem affine_access {base : Addr} {c : Crypto.BlsG2Affine.RISCV64.Invocation base} {s t : CPU} {events}
    (path : Crypto.BlsG2Affine.RISCV64.Native c s events t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact allowed
  | segment _ _ path => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after path a allowed
  | inverse _ _ _ _ path => exact quadratic_access path a allowed
  | append _ _ first last => exact last (first allowed)

theorem Context.restore {base : Addr} {c : Invocation base} {s t : CPU} (ctx : Context c s)
    (perm : ∀ p, t.mem.perm p = s.mem.perm p)
    (permitted : ∀ a : Access, a.permitted s.mem = true → a.permitted t.mem = true)
    (shared : ∀ p, (scope base c.cpu).shared p → t.mem.cells p = s.mem.cells p) :
    Context c t := by
  have exec (p : Addr) (n : Nat) : t.mem.canExec p n = s.mem.canExec p n := by
    simp only [Arm64.Memory.canExec,allPerm_eq_of_perm perm (·.x)]
  refine ⟨⟨?_,?_,?_⟩,fun p => (perm p).trans (ctx.permissions p),fun a h => permitted a (ctx.permission a h),?_⟩
  · intro i j fits
    let p := i.address c.cpu base+BitVec.ofNat 64 j
    have protectedByte : codeMember base c.cpu p :=
      ⟨i,caller_region_contains_offset (i.extent c.cpu base) (ctx.mapped.sail i).window.noWrap _ (by change j < Crypto.Keccak256.byteLength i.bytes+2; omega)⟩
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (shared _ (.inl protectedByte)))).trans (ctx.mapped.loaded i j fits)
  · intro i
    exact ⟨(ctx.mapped.grants i).align,(exec _ _).trans (ctx.mapped.grants i).executable⟩
  · intro i
    let m := ctx.mapped.sail i
    exact ⟨m.window,(exec _ _).trans m.executable,m.packed⟩
  · intro p held
    exact (shared p (.inr (.inl held))).trans (ctx.constant p held)

structure AffineReturned {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base+72#64
  stack : s.reg 2 = c.cpu.reg 2-400#64
  input : s.reg 18 = c.cpu.reg 10
  output : s.reg 9 = c.cpu.reg 11
  mask : s.reg 20 = finiteMask (finite c.cpu)
  outside : ∀ p, ¬(affineFrame c.cpu).Contains p → ¬(affineScratch c.cpu).Contains p →
    s.mem.cells p = (affineCPU c.cpu).mem.cells p
  ctx : Context c s

private theorem affine_returned_for {base : Addr} {c : Invocation base} {s : CPU} {events}
    (d : Crypto.BlsG2Affine.RISCV64.Invocation (Child.affine.base base))
    (placed : d.cpu = affineCPU c.cpu)
    (path : Crypto.BlsG2Affine.RISCV64.Native d d.cpu events s)
    (r : Crypto.BlsG2Affine.RISCV64.SerialResult d s) : AffineReturned c s := by
  let e : AffineEntry c (affineCPU c.cpu) := affine_entry c
  let g : AffineGeometry c (affineCPU c.cpu) := affine_geometry e
  have outside (p : Addr) (before : ¬(affineFrame c.cpu).Contains p) (out : ¬(affineScratch c.cpu).Contains p) :
      s.mem.cells p = (affineCPU c.cpu).mem.cells p := by
    rw [← placed]
    apply r.frame
    · rw [placed,g.frame]; exact before
    · rw [placed,g.output]; exact out
  have held (p : Addr) (h : (scope base c.cpu).shared p) :
      s.mem.cells p = (affineCPU c.cpu).mem.cells p :=
    outside p (fun clash => c.separated p (.inr (affine_frame_inside c p clash)) h)
      (fun clash => c.separated p (.inr (affine_scratch_inside c p clash)) h)
  have perm := affine_perm path
  have read := affine_access path
  rw [placed] at perm read
  have regs (id : Reg) (h : id ∈ Crypto.BlsG2Affine.RISCV64.AbiRegs) :
      s.reg id = (affineCPU c.cpu).reg id := (r.regs id h).trans (congrArg (fun st : CPU => st.reg id) placed)
  exact ⟨r.returns.trans ((congrArg (fun st : CPU => st.reg 1) placed).trans e.link),
    r.stack.trans ((congrArg (fun st : CPU => st.reg 2) placed).trans e.stack),
    (regs _ (by decide)).trans e.point,(regs _ (by decide)).trans e.result,
    (regs _ (by decide)).trans (e.mask.trans (congrArg finiteMask (finite_scan c))),
    outside,e.ctx.restore perm read held⟩

theorem affine_returned {base : Addr} {c : Invocation base} {s : CPU} {events}
    (path : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) events s)
    (r : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s) : AffineReturned c s :=
  affine_returned_for (affineCall c) rfl path r

end Crypto.BlsPsi.RISCV64
