import Proofs.BlsIsoMapG2.RISCVArguments

namespace Crypto.BlsIsoMapG2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64.SailPort (RAMWindow ChunkCodePlacement)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice frame_base_end)

structure Context {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  mapped : Mapped c.cpu s
  permissions : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  permission : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true
  constant : ∀ p, constants c.cpu p → s.mem.cells p = c.cpu.mem.cells p

theorem Context.initial {base : Addr} (c : Invocation base) : Context c c.cpu :=
  ⟨c.mapped, fun _ => rfl, fun _ grant => grant, fun _ _ => rfl⟩

theorem Mapped.grants {origin now : CPU} (map : Mapped origin now) (i : Image) :
    CodeGrants i.bytes (i.address origin) now := by
  refine ⟨map.aligned i, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro n valid
  exact (allPerm_true_iff _ _ _ _).mp (map.exec i) n (by omega)

theorem Context.placement {base : Addr} {c : Invocation base} {s : CPU}
    (ctx : Context c s) (i : Image) : ChunkCodePlacement i.bytes (i.address c.cpu) s.mem :=
  ⟨(c.placement i).window, ctx.mapped.exec i, (c.placement i).packed⟩

theorem Context.canRead {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (grant : c.cpu.mem.canRead p 1 = true) : s.mem.canRead p 1 = true := by
  have owns : (Access.read p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using grant
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.permission (.read p .byte) owns

theorem Context.canWrite {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (p : Addr) (grant : c.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
  have owns : (Access.write p .byte).permitted c.cpu.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using grant
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using ctx.permission (.write p .byte) owns

private theorem Context.step {base : Addr} {c : Invocation base} {s : CPU} (ctx : Context c s)
    (op : Op) (granted : (op.accesses s).all (Access.permitted s.mem) = true) : Context c (op.step s) := by
  have perms := op.permissions s
  refine ⟨⟨?_, ?_, ctx.mapped.aligned⟩, fun p => (perms p).trans (ctx.permissions p),
    fun a grant => Op.permitted_after op s a (ctx.permission a grant), ?_⟩
  · intro i offset fits
    let p := i.address c.cpu + BitVec.ofNat 64 offset
    have executable : (s.mem.perm p).x = true := (allPerm_true_iff _ _ _ _).mp
      (ctx.mapped.exec i) offset (by omega)
    have unchanged := op.protected_cell s p granted (by simp [executable])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ unchanged)).trans (ctx.mapped.code i offset fits)
  · intro i
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm perms (·.x)]
    exact ctx.mapped.exec i
  · intro p held
    have permissions := c.permissions.preserved ctx.permissions
    have cannotWrite : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases w : (s.mem.perm p).w && !(s.mem.perm p).x
      · rfl
      · exact False.elim (c.ambientConstantReadOnly p held (permissions.write p w))
    exact (op.protected_cell s p granted cannotWrite).trans (ctx.constant p held)

theorem Context.advance {base atCode : Addr} {c : Invocation base} {s t : CPU}
    {bytes : List (Array UInt8)} {events : List (List Access)}
    (ctx : Context c s) (path : Replay bytes atCode s events t) : Context c t := by
  induction path with
  | nil => exact ctx
  | step _ asked _ ih => exact ih (ctx.step _ asked)

theorem address_aligned {base : Addr} (c : Invocation base) (op : Operand) :
    (op.address (layout c.cpu)).toNat % 8 = 0 := by
  have work : (layout c.cpu).workBase.toNat % 8 = 0 := by
    have avail := c.stackAvailable
    have identity := frame_base_end (c.cpu.reg 2) 592 (by unfold stackBytes at avail; omega)
    have aligned := c.stackAligned
    change (c.cpu.reg 2 - 592#64).toNat % 8 = 0
    omega
  have baseAligned : ((layout c.cpu).group op.group).base.toNat % 8 = 0 := by
    cases op.group
    · exact (c.input _).aligned
    · exact work
    · exact c.output.aligned
  have offsetAligned : op.offset % 8 = 0 := by
    cases op <;> rename_i i <;> [cases i; fin_cases i] <;> decide
  rw [Operand.address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, baseAligned, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), offsetAligned]

theorem operand_window {base : Addr} (c : Invocation base) (op : Operand) : Window (op.region (layout c.cpu)) := by
  refine ⟨op.valid (valid_layout c), address_aligned c op, ?_⟩
  have workRAM : RAMWindow (layout c.cpu).workBase 480 := by
    have slice := c.stackRAM.offset (k := 1248) (size := 480)
      (by change 1248 + 480 ≤ 1840; decide) (by decide)
    show RAMWindow ((layout c.cpu).group .work).base ((layout c.cpu).group .work).bytes
    rw [work_slice]
    exact slice
  rcases op with i | i
  · cases i
    · exact (c.input false).ram.offset (k := 0) (size := 96) (by change 0 + 96 ≤ 192; decide) (by decide)
    · exact (c.input false).ram.offset (k := 96) (size := 96) (by change 96 + 96 ≤ 192; decide) (by decide)
    · exact (c.input true).ram.offset (k := 0) (size := 96) (by change 0 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 96) (size := 96) (by change 96 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 192) (size := 96) (by change 192 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 288) (size := 96) (by change 288 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 384) (size := 96) (by change 384 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 480) (size := 96) (by change 480 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 576) (size := 96) (by change 576 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 672) (size := 96) (by change 672 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 768) (size := 96) (by change 768 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 864) (size := 96) (by change 864 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 960) (size := 96) (by change 960 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 1056) (size := 96) (by change 1056 + 96 ≤ 1248; decide) (by decide)
    · exact (c.input true).ram.offset (k := 1152) (size := 96) (by change 1152 + 96 ≤ 1248; decide) (by decide)
  · fin_cases i
    · exact workRAM.offset (k := 0) (size := 96) (by decide) (by decide)
    · exact workRAM.offset (k := 96) (size := 96) (by decide) (by decide)
    · exact workRAM.offset (k := 192) (size := 96) (by decide) (by decide)
    · exact workRAM.offset (k := 288) (size := 96) (by decide) (by decide)
    · exact workRAM.offset (k := 384) (size := 96) (by decide) (by decide)
    · exact c.output.ram.offset (k := 0) (size := 96) (by change 0 + 96 ≤ 288; decide) (by decide)
    · exact c.output.ram.offset (k := 96) (size := 96) (by change 96 + 96 ≤ 288; decide) (by decide)
    · exact c.output.ram.offset (k := 192) (size := 96) (by change 192 + 96 ≤ 288; decide) (by decide)

end Crypto.BlsIsoMapG2.RISCV64
