import Proofs.BlsG2Double.ARMResources
import Proofs.BlsFp6Mul.ARMReadability
import Proofs.BlsFp6Mul.ARMWordValue

set_option autoImplicit false

namespace Crypto.BlsG2Double.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFp2Mul (fieldRegion read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Kzg.FrMul (pack)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.ARM64 (local_codeLoaded)
open Crypto.ChaCha20.ARM64 (execute)

structure AtChild (base : Word) (l : Layout) (stage : Stage) (s : Arm64.State) : Prop where
  pc : s.pc = base + BitVec.ofInt 64 (Callee.delta (callee stage))
  pointers : Pointers l s
  output : s.readReg64 (if callee stage = .square then .x1 else .x2) = (workSlot l stage.output).base
  left : s.readReg64 .x0 = (operandRegion l stage.left).base
  right : callee stage ≠ .square → s.readReg64 .x1 = (operandRegion l stage.right).base
  link : (s.readReg64 .lr).toNat % 4 = 0
  running : s.status = .Running

theorem operand_width (l : Layout) (a : Operand) : (operandRegion l a).bytes = 96 := by
  cases a <;> rfl

theorem area_read {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Operand) (p : Word) (hit : (operandRegion (layout c.cpu) a).Contains p) :
    s.mem.canRead p 1 = true := by
  apply ctx.readable
  cases a with
  | input i => exact c.readSource p (inputSlot_inside (layout_valid c) i p hit)
  | temporary i => exact c.readStack p (work_inside c p (workSlot_inside (layout_valid c) i p hit))

theorem area_write {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (i : Fin 5) (p : Word) (hit : (workSlot (layout c.cpu) i).Contains p) :
    s.mem.canWrite p 1 = true :=
  ctx.writable p 1 (c.writeStack p (work_inside c p (workSlot_inside (layout_valid c) i p hit)))

theorem result_code {base : Word} (c : Invocation base) (i : Fin 5) (image : Image) :
    (workSlot (layout c.cpu) i).Disjoint (imageRegion base image) :=
  fun p both => c.stackCode image p ⟨work_inside c p (workSlot_inside (layout_valid c) i p both.1), both.2⟩

theorem result_constants {base : Word} (c : Invocation base) (i : Fin 5) :
    (workSlot (layout c.cpu) i).Disjoint (constantPool base) :=
  fun p both => c.stackPool p ⟨work_inside c p (workSlot_inside (layout_valid c) i p both.1), both.2⟩

theorem result_squared {base : Word} (c : Invocation base) (i : Fin 5) :
    (workSlot (layout c.cpu) i).Disjoint (squaredPool base) :=
  fun p both => c.stackSquared p ⟨work_inside c p (workSlot_inside (layout_valid c) i p both.1), both.2⟩

theorem area_alias {base : Word} (c : Invocation base) (i : Fin 5) (a : Operand) :
    (workSlot (layout c.cpu) i).base = (operandRegion (layout c.cpu) a).base ∨
      (workSlot (layout c.cpu) i).Disjoint (operandRegion (layout c.cpu) a) := by
  cases a with
  | input j =>
    exact Or.inr (fun p both => (layout_valid c).inputWork p
      ⟨inputSlot_inside (layout_valid c) j p both.2, workSlot_inside (layout_valid c) i p both.1⟩)
  | temporary j =>
    by_cases same : i = j
    · subst j
      exact Or.inl rfl
    · exact Or.inr (workSlots_disjoint (layout_valid c) i j same)

theorem area_separate {base : Word} (c : Invocation base) (i : Fin 5) (a : Operand)
    (fresh : a ≠ .temporary i) :
    (workSlot (layout c.cpu) i).Disjoint (operandRegion (layout c.cpu) a) := by
  cases a with
  | input j =>
    exact fun p both => (layout_valid c).inputWork p
      ⟨inputSlot_inside (layout_valid c) j p both.2,
        workSlot_inside (layout_valid c) i p both.1⟩
  | temporary j =>
    exact workSlots_disjoint (layout_valid c) i j
      (fun same => fresh (congrArg Operand.temporary same.symm))

theorem area_aligned {base : Word} (c : Invocation base) (a : Operand) :
    (operandRegion (layout c.cpu) a).base.toNat % 8 = 0 := by
  have h : ((layout c.cpu).work &&& 15#64) = 0#64 :=
    aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide)
  have m : (layout c.cpu).work.toNat % 16 = 0 := by
    have v := congrArg BitVec.toNat h
    rw [BitVec.toNat_and] at v
    change _ &&& (2^4-1) = 0 at v
    rwa [Nat.and_two_pow_sub_one_eq_mod] at v
  have atWork : (layout c.cpu).work.toNat % 8 = 0 := by
    rw [← Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 16), m]
  have plus (p : Word) (i : Nat) (aligned : p.toNat % 8 = 0) :
      (p + BitVec.ofNat 64 ((96 : Nat) * i)).toNat % 8 = 0 := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), aligned]
    omega
  cases a
  · exact plus _ _ c.alignedSource
  · exact plus _ _ atWork

theorem child_allocated {base : Word} (c : Invocation base) {s : Arm64.State}
    (atWork : s.sp = (layout c.cpu).work) :
    BlsFp2Mul.ARM64.stackRegion s = (layout c.cpu).spill := by
  unfold BlsFp2Mul.ARM64.stackRegion BlsFp2Mul.ARM64.allocated BlsFp2Mul.ARM64.frameBytes
  rw [atWork]
  have addr : c.cpu.sp - 512#64 - 384#64 = c.cpu.sp - 896#64 := by bv_omega
  simp [layout, addr]

theorem child_alignment {base : Word} (c : Invocation base) {s : Arm64.State}
    (atWork : s.sp = (layout c.cpu).work) :
    BlsFp2Mul.ARM64.allocated s &&& 15#64 = 0#64 := by
  have below := congrArg Region.base (child_allocated c atWork)
  change BlsFp2Mul.ARM64.allocated s = c.cpu.sp - 896#64 at below
  rw [below]
  exact aligned_sub _ _ (beq_iff_eq.mp c.aligned) (by decide)

theorem LinkedExecution.keeps_perms {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) : t.mem.perm p = s.mem.perm p := by
  induction path with
  | nil => rfl
  | step allowed _ _ _ _ ih => exact ih.trans (operation_permissions allowed _ p)

theorem LinkedExecution.keeps_code {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (loaded : ImagesLoaded base s) : ImagesLoaded base t := by
  induction path with
  | nil => exact loaded
  | step allowed _ _ _ _ ih =>
    apply ih
    intro image
    cases allowed with
    | localStep op => exact local_codeLoaded _ op _ (loaded image)
    | call d => rw [Crypto.Poly1305.ARM64.call_state]; exact loaded image
    | pure effect => rw [effect.keepsMemory]; exact loaded image
    | selectLoop => rw [loop_memory]; exact loaded image

theorem LinkedExecution.keeps_read {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (path : LinkedExecution base s events t) (p : Word) (n : Nat) (read : s.mem.canRead p n = true) :
    t.mem.canRead p n = true := by
  induction path with
  | nil => exact read
  | step allowed _ _ _ _ ih =>
    apply ih
    cases allowed with
    | localStep op => exact BlsFp6Mul.ARM64.local_readable _ op _ p n read
    | call => exact read
    | pure effect => rwa [effect.keepsMemory]
    | selectLoop => rwa [loop_memory]

theorem Context.advance {base : Word} {s t : Arm64.State} {events : List InstructionObservation}
    (c : Invocation base) (ctx : Context base c.cpu s) (path : LinkedExecution base s events t)
    (same : ∀ p, constantsAt base p → t.mem.cells p = s.mem.cells p) :
    Context base c.cpu t := by
  have field : (fieldRegion (constantPool base).base).Valid := by
    have fit := c.poolValid
    change (constantPool base).base.toNat + 56 ≤ 2^64 at fit
    change (constantPool base).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨fun p => (path.keeps_perms p).trans (ctx.perms p),
    fun p n h => path.keeps_read p n (ctx.readable p n h), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← ctx.modulus]
    apply read_field_agree _ field
    intro p inside
    apply same p ∘ Or.inl
    change _ ∧ p.toNat < (constantPool base).base.toNat + 48 at inside
    exact ⟨inside.1, by change p.toNat < (constantPool base).base.toNat + 56; omega⟩
  · rw [← ctx.inverse]
    apply read64_eq_of_cells
    intro i
    apply same _ ∘ Or.inl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change 48 + i.val < 56; have := i.isLt; omega)
  · rw [← ctx.squared]
    apply congrArg pack
    exact BlsFp2Mul.ARM64.readWords_of_cells _ _ c.squaredValid (fun p held => same p (.inr (.inl held)))

  · intro op
    rw [← ctx.squareModulus op]
    have sameRegion : fieldRegion (squarePool base op).base = BlsFp12Conjugate.slice (squarePool base op) 0 48 := by
      simp [fieldRegion, BlsFp12Conjugate.slice]
    apply read_field_agree _
    · rw [sameRegion]
      exact BlsFp12Conjugate.slice_valid _ _ _ (c.squarePoolValid op) (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (by decide)
    · intro p held
      apply same p (.inr (.inr ⟨op, ?_⟩))
      rw [sameRegion] at held
      exact BlsFp12Conjugate.slice_inside _ _ _ (c.squarePoolValid op)
        (by cases op <;> first | exact (by decide : 48 ≤ 48) | exact (by decide : 48 ≤ 56)) (by decide) p held
  · rw [← ctx.squareInv]
    apply read64_eq_of_cells
    intro i
    apply same _ (.inr (.inr ⟨.multiply, ?_⟩))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ (c.squarePoolValid _) _ (by change 48 + i.val < 56; have := i.isLt; omega)

theorem Context.after_child {base : Word} {s t : Arm64.State} {events : List InstructionObservation} {stage : Stage}
    (c : Invocation base) (ctx : Context base c.cpu s) (path : LinkedExecution base s events t)
    (effect : StageEffect (layout c.cpu) stage s.mem t.mem) : Context base c.cpu t := by
  apply ctx.advance c path
  intro p held
  apply effect.frame
  · intro hit
    rcases held with pool | squared | ⟨operation, square⟩
    · exact c.stackPool p ⟨spill_inside c p hit, pool⟩
    · exact c.stackSquared p ⟨spill_inside c p hit, squared⟩
    · exact c.stackSquarePool operation p ⟨spill_inside c p hit, square⟩
  · intro hit
    rcases held with pool | squared | ⟨operation, square⟩
    · exact result_constants c stage.output p ⟨hit, pool⟩
    · exact result_squared c stage.output p ⟨hit, squared⟩
    · exact c.stackSquarePool operation p
        ⟨work_inside c p (workSlot_inside (layout_valid c) _ p hit), square⟩

end Crypto.BlsG2Double.ARM64
