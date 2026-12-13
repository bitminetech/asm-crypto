import Proofs.BlsPsi2.RISCVThroughScale

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (read8_of_cell caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

private theorem scale_perm {origin s t : CPU} {events}
    (run : Crypto.BlsFp2MulFpStandard.RISCV64.Path origin s events t) (p : Addr) : t.mem.perm p = s.mem.perm p := by
  induction run with
  | nil => rfl
  | segment _ head _ ih => exact ih.trans (Crypto.BlsFp2Inverse.RISCV64.segment_permissions head p)

private theorem scale_access {origin s t : CPU} {events}
    (run : Crypto.BlsFp2MulFpStandard.RISCV64.Path origin s events t)
    (a : Access) (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction run with
  | nil => exact grant
  | segment _ head _ ih => exact ih (Crypto.BlsFp2Inverse.RISCV64.permitted_after head a grant)

theorem scale_context {base : Addr} {c : Invocation base} {s t out : CPU} {events}
    (entry : ScaleEntry c s t) (r : ScaleResult c t out events) : Context c out := by
  let before := entry.ctx
  have same := scale_perm r.circuit
  have executable (p : Addr) (n : Nat) : out.mem.canExec p n = t.mem.canExec p n := by
    simp only [Arm64.Memory.canExec,allPerm_eq_of_perm same (·.x)]
  have memory (p : Addr) (h : (scope base c.cpu).shared p) : out.mem.cells p = t.mem.cells p :=
    r.unchanged p
      (fun a => c.separated p (.inl ((scale_windows c).resultInside p a)) h)
      (fun a => c.separated p (.inr (scale_frame_inside c p a)) h)
  refine ⟨⟨?_,?_,?_⟩,fun p => (same p).trans (before.permissions p),
    fun a h => scale_access r.circuit a (before.permission a h),?_⟩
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

end Crypto.BlsPsi2.RISCV64
