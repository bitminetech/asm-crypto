import Proofs.BlsFp12Frobenius.RISCVContext

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.Baseline (Region)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFpNeg (modulus negateWords modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpNeg.RISCV64 (program leaf front locate tailCode memoryWords path serial native_registers localClobbers)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset
  allPerm_true_iff)
open Crypto.BlsFp6Neg (fp2Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.Poly1305.RISCV64 (LeafGrants align_link)
open Crypto.BlsFp12Mul (whole)

structure NegateReady (base : Addr) (initial s : CPU) (i : Fin 6) : Prop where
  pc : s.pc = negateSite base
  dst : s.reg 10#5 = scratch initial + 48#64
  src : s.reg 11#5 = laneAddr (input initial) i + 48#64
  link : s.reg 1#5 = base + 102#64
  offset : s.reg 21#5 = BitVec.ofNat 64 (96 * (i : Nat))
  power : s.reg 22#5 = BitVec.ofNat 64 (Crypto.BlsFp12Frobenius.degree i).val
  pointers : Pointers base initial s i.val
  canonical : (readWords s.mem (s.reg 11#5)).value < modulus

structure NegateResult (base : Addr) (initial before out : CPU) (i : Fin 6) : Prop where
  pc : out.pc = base + 102#64
  pointers : Pointers base initial out i.val
  offset : out.reg 21#5 = BitVec.ofNat 64 (96 * (i : Nat))
  power : out.reg 22#5 = BitVec.ofNat 64 (Crypto.BlsFp12Frobenius.degree i).val
  registers : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = before.reg r
  memory : out.mem = writeWords before.mem (scratch initial + 48#64)
    (negateWords (readWords before.mem (laneAddr (input initial) i + 48#64)))

theorem words_same (s : CPU) (a : Addr) : memoryWords s a = readWords s.mem a := rfl

set_option maxRecDepth 17000 in
set_option maxHeartbeats 6000000 in
theorem negate_stage {base : Addr} (c : Invocation base) {s : CPU} {previous}
    (prior : Path base c.cpu previous s) (i : Fin 6) (ready : NegateReady base c.cpu s i) :
    ∃ out first middle last, BlsFpNeg.RISCV64.Path (negateSite base) s first middle last ∧
      Path base s (nativeEvents ((first ++ middle) ++ last)) out ∧ NegateResult base c.cpu s out i := by
  let src := laneAddr (input c.cpu) i + 48#64
  let dst := scratch c.cpu + 48#64
  let pool := (Table.region base .pool).base
  let out := Crypto.Poly1305.RISCV64.execute program s
  have geometrySrc : (⟨src, 48⟩ : Region) = slice (fp2Region (laneAddr (input c.cpu) i)) 48 48 := rfl
  have geometryDst : (⟨dst, 48⟩ : Region) = slice (temporary c.cpu) 48 48 := by
    rw [temporary_region]
    rfl
  have geometryPool : (⟨pool, 48⟩ : Region) = slice (Table.region base .pool) 0 48 := by
    simp only [pool, slice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  have lowSrc := lane_valid c.inputValid i
  have lowDst := temporary_valid c
  have srcValid : (⟨src, 48⟩ : Region).Valid := by
    rw [geometrySrc]
    exact slice_valid _ _ _ lowSrc (by change 48 + 48 ≤ 96; decide) (by decide)
  have dstValid : (⟨dst, 48⟩ : Region).Valid := by
    rw [geometryDst]
    exact slice_valid _ _ _ lowDst (by change 48 + 48 ≤ 96; decide) (by decide)
  have poolValid : (⟨pool, 48⟩ : Region).Valid := by
    rw [geometryPool]
    exact slice_valid _ _ _ (c.tableValid .pool) (by change 0 + 48 ≤ 56; decide) (by decide)
  have srcIn (p : Addr) (inside : (⟨src, 48⟩ : Region).Contains p) : (whole (input c.cpu)).Contains p := by
    rw [geometrySrc] at inside
    exact lane_inside c.inputValid i p (slice_inside _ _ _ lowSrc (by change 48 + 48 ≤ 96; decide) (by decide) p inside)
  have dstIn (p : Addr) (inside : (⟨dst, 48⟩ : Region).Contains p) : (stack c.cpu).Contains p := by
    rw [geometryDst] at inside
    exact temporary_inside c p (slice_inside _ _ _ lowDst (by change 48 + 48 ≤ 96; decide) (by decide) p inside)
  have poolIn (p : Addr) (inside : (⟨pool, 48⟩ : Region).Contains p) : (Table.region base .pool).Contains p := by
    rw [geometryPool] at inside
    exact slice_inside _ _ _ (c.tableValid .pool) (by change 0 + 48 ≤ 56; decide) (by decide) p inside
  have readable : s.mem.canRead src 48 = true := by
    apply prior.keeps_read
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read _ _ srcValid (fun p h => c.inputRead p (srcIn p h)) 0 48 (by change 0 + 48 ≤ 48; decide)
  have writable : s.mem.canWrite dst 48 = true := by
    apply prior.keeps_write
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_write _ _ dstValid (fun p h => c.stackWrite p (dstIn p h)) 0 48 (by change 0 + 48 ≤ 48; decide)
  have coeffs : s.mem.canRead pool 48 = true := by
    apply prior.keeps_read
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      caller_region_read _ _ poolValid (fun p h => c.tableRead .pool p (poolIn p h)) 0 48 (by change 0 + 48 ≤ 48; decide)
  have srcAligned : src.toNat % 8 = 0 :=
    aligned_offset (by decide : 8 ∣ 2^64) (aligned_lane c.inputAligned i) rfl
  have dstAligned : dst.toNat % 8 = 0 :=
    aligned_offset (by decide : 8 ∣ 2^64) (scratch_aligned8 c) rfl
  have poolEq : pool = negateSite base + BitVec.ofNat 64 BlsFpNeg.riscvModulusOffset := pool_matches base
  have poolAlign : pool.toNat % 8 = 0 := by
    rw [poolEq]
    exact aligned_offset (by decide : 8 ∣ 2^64) c.negateAligned (by decide)
  have image := prior.images c
  have code : s.mem.canExec (negateSite base) 250 = true := by
    apply (allPerm_true_iff _ _ _ _).mpr
    intro n fit
    have whole := image.execute .negate
    change s.mem.canExec (negateSite base) 252 = true at whole
    exact (allPerm_true_iff _ _ _ _).mp whole n (by omega)
  have grants : LeafGrants leaf (negateSite base) s := by
    refine ⟨c.even .negate, code, ?_, ?_, ?_, ?_⟩
    · change s.mem.canRead (s.reg 11#5) 48 = true
      rw [ready.src]; exact readable
    · change (s.reg 11#5).toNat % 8 = 0
      rw [ready.src]; exact srcAligned
    · change (s.reg 10#5).toNat % 8 = 0
      rw [ready.dst]; exact dstAligned
    · change s.mem.canWrite (s.reg 10#5) 48 = true
      rw [ready.dst]; exact writable
  obtain ⟨first, middle, last, linked⟩ := path s ready.pc (image.loaded .negate) grants
    (poolEq ▸ coeffs) (poolEq ▸ poolAlign)
  have assembled := linked.full
  have separated : (⟨dst, 48⟩ : Region).Disjoint ⟨pool, 48⟩ :=
    fun p h => c.stackTable .pool p ⟨dstIn p h.1, poolIn p h.2⟩
  obtain ⟨memory, returned, _⟩ := serial s (by rw [words_same, ready.pc, ← poolEq]; exact prior.modulus c)
    (by rw [words_same]; exact ready.canonical) (by rw [ready.dst]; exact dstValid)
    (by rw [ready.pc, ← poolEq]; exact poolValid)
    (by rw [ready.dst, ready.pc, ← poolEq]; exact separated)
  have keep (r : Reg) (h : r ∉ localClobbers) : out.reg r = s.reg r := native_registers s r h
  have ret : out.pc = base + 102#64 := by
    rw [returned, ready.link]
    exact align_link _ (aligned_offset (by decide : 2 ∣ 2^64) (c.even .wrapper) (by decide : 102 % 2 = 0))
  refine ⟨out, first, middle, last, linked, ?_,
    ⟨ret, ⟨(keep _ (by decide)).trans ready.pointers.result, (keep _ (by decide)).trans ready.pointers.input,
      (keep _ (by decide)).trans ready.pointers.table, (keep _ (by decide)).trans ready.pointers.count,
      (keep _ (by decide)).trans ready.pointers.work⟩,
      (keep _ (by decide)).trans ready.offset, (keep _ (by decide)).trans ready.power, ?_, ?_⟩⟩
  · simpa only [List.append_nil] using Path.negate assembled (.nil out)
  · intro r p
    rcases p with rfl | rfl <;> exact keep _ (by decide)
  · rw [memory, ready.dst, ready.src, words_same]
    rfl

end Crypto.BlsFp12Frobenius.RISCV64
