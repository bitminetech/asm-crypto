import Proofs.BlsPsi2.RISCVNormalizeReplay

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private theorem neg_keeps_perm {origin s t : CPU} {events}
    (run : Crypto.BlsFp2NegStandard.RISCV64.Path origin s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (Crypto.BlsFp2Inverse.RISCV64.segment_permissions head p)

private theorem neg_keeps_access {origin s t : CPU} {events}
    (run : Crypto.BlsFp2NegStandard.RISCV64.Path origin s events t)
    (a : Access) (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact grant
  | segment _ head _ ih => exact ih (Crypto.BlsFp2Inverse.RISCV64.permitted_after head a grant)

theorem neg_context {base : Addr} {c : Invocation base} {initial s t : CPU} {events}
    (entry : NegEntry c initial s) (r : NegResult c s t events) : Context c t := by
  let before := entry.ctx
  have same := neg_keeps_perm r.run
  have executable (p : Addr) (n : Nat) : t.mem.canExec p n = s.mem.canExec p n := by
    simp only [Arm64.Memory.canExec,allPerm_eq_of_perm same (·.x)]
  have memory (p : Addr) (h : (scope base c.cpu).shared p) : t.mem.cells p = s.mem.cells p :=
    r.outside p
      (fun a => c.separated p (.inl ((scale_windows c).resultInside p a)) h)
      (fun a => c.separated p (.inr (neg_frame_inside c p a)) h)
  refine ⟨⟨?_,?_,?_⟩,fun p => (same p).trans (before.permissions p),
    fun a h => neg_keeps_access r.run a (before.permission a h),?_⟩
  · intro i off fits
    have code : (scope base c.cpu).shared (i.address c.cpu base+BitVec.ofNat 64 off) :=
      .inl ⟨i,caller_region_contains_offset (i.extent c.cpu base) (c.mapped.sail i).window.noWrap _
        (by change off < byteLength i.bytes+2; omega)⟩
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (memory _ code))).trans (before.mapped.loaded i off fits)
  · intro i
    exact ⟨(before.mapped.grants i).align,(executable _ _).trans (before.mapped.grants i).executable⟩
  · intro i
    have old := before.mapped.sail i
    exact ⟨old.window,(executable _ _).trans old.executable,old.packed⟩
  · intro p h
    exact (memory p (.inr h)).trans (before.constant p h)

theorem y_select_ready {base : Addr} {c : Invocation base} {initial s t : CPU} {events}
    (entry : NegEntry c initial s) (r : NegResult c s t events) :
    BeforeSelect c true t :=
  ⟨r.pc,r.point,r.mask,r.stack,neg_context entry r⟩

end Crypto.BlsPsi2.RISCV64
