import Proofs.BlsFp12MulStandard.ARMEntry
import Proofs.BlsFp6Inverse.ARMContext

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid)
open Crypto.HMACSHA256 (regionSlice_valid)
open Crypto.AES128CTR.ARM64 (RegisterFrame)

structure Context (base : Address) (origin now : State) : Prop where
  loaded : ∀ i, (imageAt base i).CodeLoaded now.mem
  read : ∀ p, origin.mem.canRead p 1 = true → now.mem.canRead p 1 = true
  write : ∀ p, origin.mem.canWrite p 1 = true → now.mem.canWrite p 1 = true
  constants : ∀ p, constantMember base p → now.mem.cells p = origin.mem.cells p

theorem aligned_child {base : Address} (c : Invocation base) (d : Int)
    (aligned : (BitVec.ofInt 64 d).toNat % 8 = 0) :
    (BlsFp6Inverse.ARM64.childBase base d).toNat % 8 = 0 := by
  rw [BlsFp6Inverse.ARM64.childBase, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
      Nat.add_mod, c.alignedBase, aligned]

open Crypto.BlsFpNeg.ARM64 (readWords)

theorem Context.modulus {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (op : ModulusUse) :
    readWords s.mem (pool base op).base = Crypto.BlsFpNeg.modulusWords := by
  have enough : 48 ≤ (pool base op).bytes := by
    cases op with
    | multiply a => cases a <;> exact of_decide_eq_true rfl
    | rotate hi => cases hi <;> exact of_decide_eq_true rfl
    | _ => exact of_decide_eq_true rfl
  refine Eq.trans ?_ (c.constantValues.moduli op)
  have valid : (⟨(pool base op).base, 48⟩ : Region).Valid := by
    have h := c.validPool op
    unfold Region.Valid at *
    dsimp
    omega
  apply Crypto.BlsFp2Mul.read_field_agree _ valid
  intro p h
  apply ctx.constants p
  refine .inr ⟨op, ?_⟩
  change (pool base op).base.toNat ≤ p.toNat ∧ p.toNat < (pool base op).base.toNat + 48 at h
  exact ⟨h.1, by have := h.2; omega⟩

theorem Context.word {base : Address} (c : Invocation base) {s : State}
    (ctx : Context base c.cpu s) (op : ModulusUse) (size : (pool base op).bytes = 56) :
    s.mem.read64 ((pool base op).base + 48#64) = c.cpu.mem.read64 ((pool base op).base + 48#64) := by
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells _
  intro i
  apply ctx.constants
  refine .inr ⟨op, ?_⟩
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ (c.validPool op) _ (by rw [size]; have := i.isLt; omega)

theorem initial_context {base : Address} (c : Invocation base) : Context base c.cpu c.cpu :=
  ⟨c.loaded, fun _ h => h, fun _ h => h, fun _ _ => rfl⟩

theorem Context.advance {base : Address} {origin s t : State} {events}
    (ctx : Context base origin s) (walk : LinkedExecution (imageAt base) s events t)
    (kept : ∀ p, constantMember base p → t.mem.cells p = s.mem.cells p) :
    Context base origin t :=
  ⟨fun i => walk.keeps_code (ctx.loaded i),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_read walk p 1 (ctx.read p allowed),
    fun p allowed => Crypto.BlsFp2Inverse.ARM64.keeps_write walk p 1 (ctx.write p allowed),
    fun p member => (kept p member).trans (ctx.constants p member)⟩

theorem read_operand {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s)
    (a : Operand) (p : Address) (held : ((layout c.cpu).field a.group a.index).Contains p) :
    s.mem.canRead p 1 = true := by
  have inside := field_inside (valid_layout c) a.group a.index p held
  apply ctx.read
  cases a with
  | input i => exact c.readInput p inside
  | other i => exact c.readOther p inside
  | result i => exact c.readOutput p inside
  | scratch i => exact c.readStack p (work_inside c p inside)
  | sums i => exact c.readStack p (sums_inside c p inside)

theorem writable {base : Address} (c : Invocation base) (d : Destination) (p : Address)
    (held : ((layout c.cpu).field d.group d.index).Contains p) : (scope base c.cpu).exclusive p := by
  have inside := field_inside (valid_layout c) d.group d.index p held
  cases d with
  | result i => exact .inl inside
  | scratch i => exact .inr (work_inside c p inside)
  | sums i => exact .inr (sums_inside c p inside)

theorem write_destination {base : Address} (c : Invocation base) {s : State} (ctx : Context base c.cpu s)
    (d : Destination) (p : Address) (held : ((layout c.cpu).field d.group d.index).Contains p) :
    s.mem.canWrite p 1 = true := by
  apply ctx.write
  exact (writable c d p held).elim (c.writeOutput p) (c.writeStack p)

theorem nested_frame (s : State) : (layout s).child = ⟨((layout s).base .scratch) - 1744#64, 1744⟩ := by
  change (⟨s.sp - 2992#64 + 0#64, 1744⟩ : Region) = ⟨s.sp - 1248#64 - 1744#64, 1744⟩
  rw [BitVec.add_zero, BitVec.sub_sub]
  rfl

def childFrame (s : State) (bytes : Nat) : Region := ⟨s.sp - BitVec.ofNat 64 bytes, bytes⟩

theorem child_frame_eq {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (bytes : Nat) (fits : bytes ≤ 1744) :
    childFrame s bytes = slice (layout c.cpu).child (1744 - bytes) bytes := by
  unfold childFrame slice
  rw [nested_frame, held.work]
  have offset : BitVec.ofNat 64 (1744 - bytes) + BitVec.ofNat 64 bytes = 1744#64 := by
    rw [← BitVec.ofNat_add, Nat.sub_add_cancel fits]
  simp only [Region.mk.injEq, and_true]
  change (c.cpu.sp - 1248#64) - BitVec.ofNat 64 bytes =
    (c.cpu.sp - 1248#64) - 1744#64 + BitVec.ofNat 64 (1744 - bytes)
  bv_omega

theorem child_frame_valid {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (bytes : Nat) (fits : bytes ≤ 1744) (positive : 0 < bytes) :
    (childFrame s bytes).Valid := by
  rw [child_frame_eq c held bytes fits]
  exact slice_valid _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1744 ≤ 2992; decide))
    (by change 1744 - bytes + bytes ≤ 1744; omega) positive

theorem child_frame_inside {base : Address} (c : Invocation base) {s : State}
    (held : Pointers c.cpu s) (bytes : Nat) (fits : bytes ≤ 1744) (positive : 0 < bytes) (p : Address)
    (member : (childFrame s bytes).Contains p) : (layout c.cpu).child.Contains p := by
  rw [child_frame_eq c held bytes fits] at member
  exact slice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1744 ≤ 2992; decide))
    (by change 1744 - bytes + bytes ≤ 1744; omega) positive p member

theorem work_aligned {base : Address} (c : Invocation base) {s : State} (h : Pointers c.cpu s) :
    s.spAligned = true := by
  rw [State.spAligned, h.work]
  rw [Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 1248#64 (eq_of_beq c.alignedSP) (by decide)]
  decide

theorem address_aligned {base : Address} (c : Invocation base) (op : Pointer) :
    (op.address (layout c.cpu)).toNat % 8 = 0 := by
  have alignedWork : ((layout c.cpu).base .scratch).toNat % 8 = 0 := by
    have h := Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 1248#64 (eq_of_beq c.alignedSP) (by decide)
    have hnat := congrArg BitVec.toNat h
    change ((c.cpu.sp - 1248#64).toNat &&& (2^4 - 1)) = 0 at hnat
    rw [Nat.and_two_pow_sub_one_eq_mod] at hnat
    change (c.cpu.sp - 1248#64).toNat % 8 = 0
    omega
  have alignedBase : ((layout c.cpu).base op.group).toNat % 8 = 0 := by
    cases op.group
    · exact c.alignedInput
    · exact c.alignedOther
    · exact alignedWork
    · change (((layout c.cpu).base .scratch) + 576#64).toNat % 8 = 0
      rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
        alignedWork]
      rfl
    · exact c.alignedOutput
  rw [Pointer.address, Layout.address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, alignedBase, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), show (288 * op.index.val) % 8 = 0 by omega]

structure ChildResult (base : Address) (origin entry out : State)
    (site : Site) (events : List InstructionObservation) : Prop where
  path : LinkedExecution (imageAt base) entry events out
  step : Step (layout origin) site entry.mem out.mem
  returnPC : out.pc = entry.readReg64 .lr
  live : out.status = .Running
  stack : out.sp = entry.sp
  registers : RegisterFrame BlsFp6Mul.ARM64.keepPlatform entry out

theorem ChildResult.pointers {base : Address} {origin entry out : State} {site events}
    (result : ChildResult base origin entry out site events) (before : Pointers origin entry) :
    Pointers origin out :=
  ⟨(result.registers.regs 20#5 (by decide)).trans before.input,
   (result.registers.regs 21#5 (by decide)).trans before.other,
    (result.registers.regs 19#5 (by decide)).trans before.result, result.stack.trans before.work⟩

theorem Context.after_child {base : Address} (c : Invocation base) {s t : State} {site events}
    (ctx : Context base c.cpu s) (result : ChildResult base c.cpu s t site events) :
    Context base c.cpu t := by
  refine ctx.advance result.path fun p held => result.step.outside p ?_ ?_
  · exact fun child => c.noConstantWrite p (.inr (child_inside c p child)) held
  · exact fun output => c.noConstantWrite p (writable c site.destination p output) held

end Crypto.BlsFp12MulStandard.ARM64
