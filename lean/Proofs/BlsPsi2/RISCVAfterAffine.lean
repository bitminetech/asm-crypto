import Proofs.BlsPsi2.RISCVThroughAffine

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.SailPort (ChunkCodePlacement)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (read8_of_cell)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)

private theorem inverse_perm {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events} (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | empty => rfl
  | segment _ _ run => exact Crypto.BlsFp2Inverse.RISCV64.segment_permissions run p
  | inverse _ _ run => exact Crypto.BlsFpInverse.RISCV64.Standard.native_permissions run p
  | append _ _ first last => exact last.trans first

private theorem affine_perm {base : Addr} {c : Crypto.BlsG2Affine.RISCV64.Invocation base}
    {s t : CPU} {events} (path : Crypto.BlsG2Affine.RISCV64.Native c s events t) (p : Addr) :
    t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | segment _ _ run => exact Crypto.BlsFp2Inverse.RISCV64.segment_permissions run p
  | inverse _ _ _ _ run => exact inverse_perm run p
  | append _ _ first last => exact last.trans first

private theorem inverse_access {base : Addr} {c : Crypto.BlsFp2Inverse.RISCV64.Invocation base}
    {s t : CPU} {events} (path : Crypto.BlsFp2Inverse.RISCV64.Native c s events t)
    (a : Access) (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | empty => exact grant
  | segment _ _ run => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after run a grant
  | inverse _ _ run => exact Crypto.BlsFpInverse.RISCV64.Standard.native_preserves_access run a grant
  | append _ _ first last => exact last (first grant)

private theorem affine_access {base : Addr} {c : Crypto.BlsG2Affine.RISCV64.Invocation base}
    {s t : CPU} {events} (path : Crypto.BlsG2Affine.RISCV64.Native c s events t)
    (a : Access) (grant : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact grant
  | segment _ _ run => exact Crypto.BlsFp2Inverse.RISCV64.permitted_after run a grant
  | inverse _ _ _ _ run => exact inverse_access run a grant
  | append _ _ first last => exact last (first grant)

private theorem affine_result_frame {address : Addr} {call : Crypto.BlsG2Affine.RISCV64.Invocation address}
    {out : CPU} (result : Crypto.BlsG2Affine.RISCV64.SerialResult call out) (p : Addr)
    (notStack : ¬(Crypto.BlsG2Affine.RISCV64.frame call.cpu).Contains p)
    (notOutput : ¬(Crypto.BlsG2Affine.RISCV64.outputArea call.cpu).Contains p) :
    out.mem.cells p = call.cpu.mem.cells p :=
  result.frame p notStack notOutput

attribute [local irreducible] affineCPU in
set_option maxRecDepth 14000 in
theorem affine_preserves {base : Addr} {c : Invocation base} {s : CPU}
    (result : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s)
    (p : Addr) (outside : ¬(affineFrame c.cpu).Contains p) (out : ¬(scratch c.cpu).Contains p) :
    s.mem.cells p = (affineCPU c.cpu).mem.cells p := by
  have geo := affine_geometry (affine_entry c)
  have frame : ¬(Crypto.BlsG2Affine.RISCV64.frame (affineCPU c.cpu)).Contains p := by
    rw [geo.frame]
    exact outside
  have output : ¬(Crypto.BlsG2Affine.RISCV64.outputArea (affineCPU c.cpu)).Contains p := by
    rw [geo.output]
    exact out
  exact affine_result_frame (call := affineCall c) (out := s) result p frame output

attribute [local irreducible] affineCPU in
set_option maxRecDepth 14000 in
theorem affine_context {base : Addr} {c : Invocation base} {s : CPU} {events}
    (path : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) events s)
    (result : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s) : Context c s := by
  have before := (affine_entry c).ctx
  have same := affine_perm (c := affineCall c) (s := affineCPU c.cpu) path
  have perms (p : Addr) : s.mem.perm p = c.cpu.mem.perm p := (same p).trans (before.permissions p)
  have exe (p : Addr) (n : Nat) : s.mem.canExec p n = (affineCPU c.cpu).mem.canExec p n := by
    simp only [Arm64.Memory.canExec,allPerm_eq_of_perm same (·.x)]
  have memory (p : Addr) (held : (scope base c.cpu).shared p) :
      s.mem.cells p = (affineCPU c.cpu).mem.cells p :=
    affine_preserves (c := c) result p
      (fun h => c.separated p (.inr (affine_frame_inside c p h)) held)
      (fun h => c.separated p (.inr (scratch_inside c p h)) held)
  refine ⟨⟨?_,?_,?_⟩,perms,fun a h => affine_access (c := affineCall c) (s := affineCPU c.cpu) path a (before.permission a h),?_⟩
  · intro i off limit
    have shared : (scope base c.cpu).shared (i.address c.cpu base+BitVec.ofNat 64 off) := by
      exact .inl ⟨i,Crypto.ARM64.Imported.caller_region_contains_offset (i.extent c.cpu base) (c.mapped.sail i).window.noWrap _
        (by change off < Crypto.Keccak256.byteLength i.bytes+2; omega)⟩
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (memory _ shared))).trans (before.mapped.loaded i off limit)
  · intro i
    exact ⟨(before.mapped.grants i).align,(exe _ _).trans (before.mapped.grants i).executable⟩
  · intro i
    let old := before.mapped.sail i
    exact ⟨old.window,(exe _ _).trans old.executable,old.packed⟩
  · intro p h
    exact (memory p (.inr h)).trans (before.constant p h)

end Crypto.BlsPsi2.RISCV64
