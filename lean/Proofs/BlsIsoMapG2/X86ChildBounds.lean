import Proofs.BlsIsoMapG2.X86Context
import Proofs.BlsFp2Inverse.X86Memory
import Proofs.BlsFp6Mul.X86Operands

namespace Crypto.BlsIsoMapG2.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp12Conjugate (words_agree)
open Crypto.Poly1305.X86_64 (CodeAuthority)

def childFrame (s : Cpu) (bytes : Nat) : Region :=
  regionSlice (frame s) (1160 - bytes) bytes

theorem child_frame_at {origin s : Cpu} {site : Site} {off : Nat}
    (entry : Entered origin s site off) {n : Nat} (fit : n ≤ 1160) :
    (⟨s.regs.get .rsp - BitVec.ofNat 64 n, n⟩ : Region) = childFrame origin n := by
  have identity (sp : Val) : sp - 536#64 - 8#64 - BitVec.ofNat 64 n =
      sp - 1704#64 + BitVec.ofNat 64 (1160 - n) := by
    have shape : 1704#64 = 536#64 + 8#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 (1160 - n) := by
      change BitVec.ofNat 64 1704 = BitVec.ofNat 64 536 + BitVec.ofNat 64 8 +
        BitVec.ofNat 64 n + BitVec.ofNat 64 (1160 - n)
      simp only [← BitVec.ofNat_add]
      have h : 536 + 8 + n + (1160 - n) = 1704 := by omega
      rw [h]
    rw [shape]
    simp only [← BitVec.sub_sub, BitVec.sub_add_cancel]
  rw [entry.sp]
  exact congrArg (fun p => Region.mk p n) (identity (origin.regs.get .rsp))

theorem child_frame_valid {base : Val} (c : Invocation base) {n : Nat} (fits : n ≤ 1160) :
    (childFrame c.cpu n).Valid := by
  apply regionSlice_valid _ _ _ (frame_valid c)
  change 1160 - n + n ≤ 1704
  omega

theorem child_frame_inside {base : Val} (c : Invocation base) {n : Nat} (fit : n ≤ 1160)
    (p : Val) (held : (childFrame c.cpu n).Contains p) : (layout c.cpu).child.Contains p := by
  rw [child_slice]
  have sub : childFrame c.cpu n = regionSlice (regionSlice (frame c.cpu) 0 1168) (1160 - n) n := by
    simp [childFrame, regionSlice]
  rw [sub] at held
  exact regionSlice_inside _ _ _ (regionSlice_valid _ _ _ (frame_valid c) (by change 1168 ≤ 1704; decide))
    (by change 1160 - n + n ≤ 1168; omega) _ held

theorem child_frame_separate {base : Val} (c : Invocation base) {site : Site} {off : Nat}
    {s : Cpu} (entry : Entered c.cpu s site off) {n : Nat} (fits : n ≤ 1160) :
    (childFrame c.cpu n).Disjoint (⟨s.regs.get .rsp, 8⟩ : Region) := by
  unfold childFrame
  rw [link_slice entry]
  exact regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by omega)
    (by change 1160 + 8 ≤ 1704; decide)

def shortPool (s : Cpu) := regionSlice (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)) 0 48

theorem pool_bytes (s : Cpu) : (Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase s)).bytes = 56 := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> rfl

theorem short_pool_valid {base : Val} (c : Invocation base) : (shortPool c.cpu).Valid :=
  regionSlice_valid _ _ _ c.poolValid (by rw [pool_bytes]; decide)

theorem short_pool_held {base : Val} (c : Invocation base) (p : Val)
    (held : (shortPool c.cpu).Contains p) : constants c.cpu p :=
  .inl <| .inr (.inr (.inl (regionSlice_inside _ _ _ c.poolValid (by rw [pool_bytes]; decide) p held)))

theorem short_pool_match {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s) :
    readLimbs s.mem (shortPool c.cpu).base = Crypto.BlsFpNeg.modulusWords := by
  have ready : readLimbs c.cpu.mem (shortPool c.cpu).base = Crypto.BlsFpNeg.modulusWords := by
    change readLimbs c.cpu.mem ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase c.cpu)).base + 0#64) = _
    rw [BitVec.add_zero]
    exact c.poolMatch
  rw [← ready, limbs_view, limbs_view]
  have same : (⟨(shortPool c.cpu).base, 48⟩ : Region) = shortPool c.cpu := rfl
  exact words_agree _ _ (same.symm ▸ short_pool_valid c) (fun p hit => ctx.constants p (short_pool_held c p (same ▸ hit)))

theorem operand_alias {origin : Cpu} (valid : (layout origin).Valid) (i : Fin 8) (op : Operand) :
    ((Operand.work i).region (layout origin)).base = (op.region (layout origin)).base ∨
    ((Operand.work i).region (layout origin)).Disjoint (op.region (layout origin)) := by
  by_cases eq : Operand.work i = op
  · exact .inl (congrArg (fun a => (a.region (layout origin)).base) eq)
  · exact .inr (Operand.disjoint valid eq)

theorem continuation_canonical {base : Val} (c : Invocation base) {s : Cpu} {site : Site} {off : Nat}
    (entry : Entered c.cpu s site off) (member : (site, off) ∈ stages) :
    canonical (s.mem.readSize .q (s.regs.get .rsp)) = true := by
  rw [entry.continuation]
  have valid := c.canonicalLink (site, off) member
  change canonical (resume off base) = true at valid
  exact (congrArg (resume off) c.pc).symm ▸ valid

theorem operand_aligned {base : Val} (c : Invocation base) (op : Operand) :
    (op.address (layout c.cpu)).toNat % 8 = 0 := by
  have work : (layout c.cpu).workBase.toNat % 8 = 0 := by
    have available := c.stackAvailable
    change 1704 ≤ _ at available
    have endFrame := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 536 (by omega)
    have valid := c.stackAligned
    change (c.cpu.regs.get .rsp - 536#64).toNat % 8 = 0
    omega
  have aligned : ((layout c.cpu).group op.group).base.toNat % 8 = 0 := by
    cases op.group
    · exact c.inputAligned _
    · exact work
    · exact c.outputAligned
  have offset : op.offset % 8 = 0 := by cases op <;> rename_i i <;> [cases i; fin_cases i] <;> decide
  rw [Operand.address, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),
    Nat.add_mod, aligned, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), offset]

theorem nested_stack_aligned {base : Val} (c : Invocation base) {s : Cpu} {site : Site} {off : Nat}
    (entry : Entered c.cpu s site off) : (s.regs.get .rsp).toNat % 16 = 8 := by
  rw [entry.sp, show (layout c.cpu).workBase = c.cpu.regs.get .rsp - 536#64 from rfl, BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 544#64).toNat % 16 = 8
  have enough := c.stackAvailable
  change 1704 ≤ _ at enough
  have endFrame := Crypto.HMACSHA256.frame_base_end (c.cpu.regs.get .rsp) 544 (by omega)
  have aligned := c.stackAligned
  omega

open Crypto.X86_64 (byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem pool_word {base : Val} (c : Invocation base) {child : Cpu} (ctx : Context c.cpu child) :
    child.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase c.cpu)).base + 48#64) =
      c.cpu.mem.readSize .q ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase c.cpu)).base + 48#64) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply ctx.constants
  exact .inl <| .inr (.inr (.inl (caller_region_contains_offset _ c.poolValid _ (by
    rw [pool_bytes]; omega))))

theorem kept_pool {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s) :
    let pool := Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase c.cpu)
    Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) pool.base = Crypto.BlsFpNeg.modulusWords ∧
      s.mem.readSize .q (pool.base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  have first := short_pool_match c ctx
  change readLimbs s.mem
      ((Crypto.BlsFp2Inverse.X86_64.pool hasADX (inverseBase c.cpu)).base + 0#64) = _ at first
  rw [BitVec.add_zero, limbs_view] at first
  exact ⟨first, (pool_word c ctx).trans c.inverseMatch⟩


open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

theorem weaken_replay {Kind : Type} {image : Family Kind} {a b : Authority} {s t : Cpu}
    {events : List Event} (rights : Subset a b) (run : LinkedReplay image a s events t) :
    LinkedReplay image b s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

theorem arithmetic_fit (s : Cpu) (op : BlsFp2MulStandard.Operation) :
    48 ≤ (arithmeticPool s op).bytes := by
  cases ‹FeatureProfile› with
  | mk fast => cases fast <;> cases op <;> first | (change 48 ≤ 48; decide) | (change 48 ≤ 56; decide)

theorem arithmetic_match {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s)
    (op : BlsFp2MulStandard.Operation) :
    Crypto.BlsFpNeg.ARM64.readWords (byteView s.mem) (arithmeticPool c.cpu op).base = Crypto.BlsFpNeg.modulusWords := by
  have matchAt := c.arithmeticMatch op
  rw [limbs_view] at matchAt
  refine Eq.trans ?_ matchAt
  have width := arithmetic_fit c.cpu op
  let area := arithmeticPool c.cpu op
  have valid := c.arithmeticValid op
  change area.base.toNat + area.bytes ≤ 2^64 at valid
  change 48 ≤ area.bytes at width
  apply words_agree
  · change area.base.toNat + 48 ≤ 2^64
    omega
  · intro p hit
    apply ctx.constants
    refine .inr ⟨op, ?_⟩
    change area.base.toNat ≤ p.toNat ∧ p.toNat < area.base.toNat + 48 at hit
    change area.base.toNat ≤ p.toNat ∧ p.toNat < area.base.toNat + area.bytes
    omega

theorem arithmetic_inverse {base : Val} (c : Invocation base) {s : Cpu} (ctx : Context c.cpu s) :
    s.mem.readSize .q ((arithmeticPool c.cpu .multiply).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse := by
  refine Eq.trans ?_ c.arithmeticInverse
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply ctx.constants
  have w : (arithmeticPool c.cpu .multiply).bytes = 56 := by
    cases ‹FeatureProfile› with | mk fast => cases fast <;> rfl
  exact .inr ⟨_, caller_region_contains_offset _ (c.arithmeticValid .multiply) _ (by rw [w]; omega)⟩

theorem arithmetic_read {base : Val} (c : Invocation base) (op : BlsFp2MulStandard.Operation) :
    Read (arithmeticPool c.cpu op) c.authority :=
  fun p h => c.readConstants p (.inr ⟨op, h⟩)

theorem read_value (l : Layout) (m : Mem) (a : Operand) :
    (Crypto.BlsFp6Neg.readFp2 (byteView m) (a.address l)).values = read l m a := by
  unfold read
  simp only [limbs_view]
  rfl

end Crypto.BlsIsoMapG2.X86_64
