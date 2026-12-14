import Proofs.BlsFp6Inverse.RISCVInverseStage
import Proofs.BlsFp12MulStandard.RISCVChildPaths
import Proofs.BlsFp12Mul.RISCVPlatform

namespace Crypto.BlsFp12MulStandard.RISCV64

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell canExec_cells_eq)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay fetch_instruction decoded_bytes)
open Crypto.BlsFp12Mul.RISCV64 (platformByte)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.RISCV64.SailPort (RAMWindow)

abbrev Kept := BlsFp6Inverse.RISCV64.Kept

structure ChildResult {base : Addr} (c : Invocation base) (s t : CPU) (site : Site)
    (trace : List (List Access)) : Prop where
  path : Native c s trace t
  context : Context c t
  step : Step (layout c.cpu) site s.mem t.mem
  returns : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  kept : Kept s t

theorem Context.of_kept {base : Addr} {c : Invocation base} {s t : CPU}
    (ctx : Context c s) (perms : ∀ p, t.mem.perm p = s.mem.perm p)
    (permission : ∀ a : Access, a.permitted s.mem = true → a.permitted t.mem = true)
    (untouched : ∀ p, ¬(scope c.cpu).exclusive p → t.mem.cells p = s.mem.cells p) :
    Context c t := by
  have code (i : Image) (j : Nat) (fits : j < byteLength i.bytes + 2) :
      t.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) = s.mem.cells (i.address c.cpu + BitVec.ofNat 64 j) := by
    apply untouched
    intro exclusive
    exact c.separated _ exclusive (.inl ⟨i, caller_region_contains_offset (i.region c.cpu)
      (c.placement i).window.noWrap j fits⟩)
  refine ⟨⟨?_, ?_, ctx.mapped.aligned, ?_⟩, fun p => (perms p).trans (ctx.permissions p), ?_, ?_⟩
  · intro i j fits
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ (code i j (by omega)))).trans (ctx.mapped.code i j fits)
  · intro i
    exact (canExec_cells_eq _ _ _ _ (code i)).trans (ctx.mapped.exec i)
  · intro rotate j fits
    let i := fetchImage rotate
    have bound : j < 2 := by cases rotate <;> exact fits
    have keep := code i (byteLength i.bytes + j) (by omega)
    exact (read8_of_cell _ keep).trans (ctx.mapped.suffix rotate j fits)
  · exact fun a granted => permission a (ctx.permission a granted)
  · intro p held
    exact (untouched p (fun w => c.separated p w (.inr (.inl held)))).trans (ctx.constant p held)

def nestedStack (s : CPU) (bytes : Nat) : Region :=
  ⟨s.reg 2#5 - BitVec.ofNat 64 bytes, bytes⟩

theorem nested_stack_slice {origin s : CPU} {site off} (entry : Entered origin s site off)
    (bytes : Nat) (fit : bytes ≤ 1840) :
    nestedStack s bytes = regionSlice (frame origin) (1840 - bytes) bytes := by
  have sum : BitVec.ofNat 64 (1840 - bytes) + BitVec.ofNat 64 bytes = 1840#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fit]
  unfold nestedStack regionSlice
  rw [entry.pointers.work]
  change (⟨origin.reg 2#5 - 1264#64 - BitVec.ofNat 64 bytes, bytes⟩ : Region) =
    ⟨origin.reg 2#5 - 3104#64 + BitVec.ofNat 64 (1840 - bytes), bytes⟩
  simp only [Region.mk.injEq, and_true]
  bv_omega

theorem nested_stack_inside {base : Addr} (c : Invocation base) {s : CPU} {site off}
    (entry : Entered c.cpu s site off) (bytes : Nat) (fit : bytes ≤ 1840)
    (p : Addr) (held : (nestedStack s bytes).Contains p) :
    (layout c.cpu).child.Contains p := by
  have child : (layout c.cpu).child = regionSlice (frame c.cpu) 0 1840 := by
    simp only [regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    rfl
  have inner : regionSlice (frame c.cpu) (1840 - bytes) bytes =
      regionSlice (regionSlice (frame c.cpu) 0 1840) (1840 - bytes) bytes := by
    simp [regionSlice]
  rw [nested_stack_slice entry bytes fit, inner] at held
  rw [child]
  exact regionSlice_inside _ _ _
    (regionSlice_valid _ _ _ (frame_valid c) (by decide : 0 + 1840 ≤ 3104))
    (by change 1840 - bytes + bytes ≤ 1840; omega) p held

theorem destination_alias (l : Layout) (v : l.Valid) (d : Destination) (a : Operand) :
    l.address d.group d.index = l.address a.group a.index ∨
      (l.field d.group d.index).Disjoint (l.field a.group a.index) := by
  by_cases group : d.group = a.group
  · by_cases index : d.index = a.index
    · exact .inl (by rw [group, index])
    · exact .inr (fields_disjoint v (by simp [Destination.writable]) (.inr index))
  · exact .inr (fields_disjoint v (by simp [Destination.writable]) (.inl group))

theorem field_child {l : Layout} (v : l.Valid) (g : Group) (i : Fin 2) :
    l.child.Disjoint (l.field g i) :=
  fun p h => v.childApart g p ⟨h.1, field_inside v g i p h.2⟩

theorem nested_stack_valid {base : Addr} (c : Invocation base) {s : CPU} {site off}
    (entry : Entered c.cpu s site off) (bytes : Nat) (fit : bytes ≤ 1840) :
    (nestedStack s bytes).Valid := by
  rw [nested_stack_slice entry bytes fit]
  exact regionSlice_valid _ _ _ (frame_valid c) (by change 1840 - bytes + bytes ≤ 3104; omega)

theorem nested_stack_alignment {base : Addr} (c : Invocation base) {s : CPU} {site off}
    (entry : Entered c.cpu s site off) (bytes : Nat) (align : bytes % 8 = 0) :
    (nestedStack s bytes).base.toNat % 8 = 0 := by
  have baseAligned := address_aligned c .scratch 0
  change (((layout c.cpu).base .scratch) + 0#64).toNat % 8 = 0 at baseAligned
  rw [BitVec.add_zero] at baseAligned
  change (s.reg 2#5 - BitVec.ofNat 64 bytes).toNat % 8 = 0
  rw [entry.pointers.work]
  rw [BitVec.sub_eq_add_neg, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, baseAligned]
  have neg : (-(BitVec.ofNat 64 bytes)).toNat % 8 = 0 := by
    rw [BitVec.toNat_neg, BitVec.toNat_ofNat]
    have divisible : bytes % 2^64 % 8 = 0 :=
      (Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)).trans align
    have bounded : bytes % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
    omega
  simp only [neg, Nat.zero_add, Nat.zero_mod]

theorem operand_read_at {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (a : Operand) :
    BlsFp2Square.RISCV64.ReadWindow ((layout c.cpu).field a.group a.index) s.mem :=
  range_read (field_valid (valid_layout c) a.group a.index) (address_aligned c a.group a.index)
    (fun p hit => ctx.canRead p (by
      have inside := field_inside (valid_layout c) a.group a.index p hit
      cases a with
      | other i => exact c.readOther p inside
      | input i => exact c.readInput p inside
      | result i => exact c.readOutput p inside
      | scratch i => exact c.readStack p (work_inside c p inside)
      | sums i => exact c.readStack p (sums_inside c p inside)))

theorem destination_write_at {base : Addr} (c : Invocation base) {s : CPU} (ctx : Context c s)
    (a : Destination) :
    BlsFp2Square.RISCV64.WriteWindow ((layout c.cpu).field a.group a.index) s.mem :=
  range_write (field_valid (valid_layout c) a.group a.index) (address_aligned c a.group a.index)
    (fun p hit => ctx.canWrite p ((output_exclusive c a p hit).elim (c.writeOutput p) (c.writeStack p)))

theorem replay_platform {base : Addr} {c : Invocation base} {s t : CPU} {events} {image : Image}
    (replay : Replay image.bytes (image.address c.cpu) s events t) (ctx : Context c s)
    (safe : image.bytes.all platformByte = true)
    (r : Reg) (which : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction replay with
  | nil => rfl
  | @step s out op events fetched allowed rest ih =>
    obtain ⟨decoded⟩ := decoded_bytes (fetch_instruction (ctx.mapped.code image) fetched)
    have member : decoded.bytes ∈ image.bytes :=
      (congrArg (fun bs => decoded.bytes ∈ bs) decoded.partition).mpr
        (List.mem_append_right _ List.mem_cons_self)
    have keep := List.all_eq_true.mp safe _ member
    unfold platformByte at keep
    rw [decoded.decoded] at keep
    have both : op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5 := of_decide_eq_true keep
    have target : op.registerTarget ≠ some r := by
      rcases which with rfl | rfl
      · exact both.1
      · exact both.2
    exact (ih (ctx.advance (.step fetched allowed (.nil _)))).trans (op.keeps_register s r target)

theorem restored_frame {s t : CPU}
    (saved : ∀ i : Fin 13, t.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register =
      s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i.val).register)
    (platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r) : Kept s t := by
  intro r member
  simp only [BlsFp6Inverse.RISCV64.AbiRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact platform 3#5 (.inl rfl)
  · exact platform 4#5 (.inr rfl)
  all_goals first | exact saved 1 | exact saved 2 | exact saved 3 | exact saved 4 | exact saved 5 |
    exact saved 6 | exact saved 7 | exact saved 8 | exact saved 9 | exact saved 10 | exact saved 11 | exact saved 12

end Crypto.BlsFp12MulStandard.RISCV64
