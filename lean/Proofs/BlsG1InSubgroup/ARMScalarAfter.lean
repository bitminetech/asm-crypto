import Proofs.BlsG1InSubgroup.ARMScalarAuthority
import Proofs.BlsG1InSubgroup.ARMFieldStageFrame

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsG1Mul.ARM64.Standard (EntryCode doubleBase addBase outerStack)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

private theorem pool_word {initial s t : State} {pool : Region}
    (frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a)
    (away : (workingStack initial).Disjoint pool) (valid : pool.Valid)
    (offset : Nat) (fits : offset + 8 ≤ pool.bytes) :
    t.mem.read64 (pool.base + BitVec.ofNat 64 offset) = s.mem.read64 (pool.base + BitVec.ofNat 64 offset) := by
  apply read64_eq_of_cells
  intro i
  apply frame
  intro hit
  apply away _ ⟨hit, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ valid _ (by have := i.isLt; omega)

private theorem pool_field {initial s t : State} {pool : Region}
    (frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a)
    (away : (workingStack initial).Disjoint pool) (valid : pool.Valid) (fits : 48 ≤ pool.bytes) :
    readWords t.mem pool.base = readWords s.mem pool.base := by
  have eq (off : Nat) (bound : off + 8 ≤ 48) := pool_word frame away valid off (bound.trans fits)
  have h0 : t.mem.read64 pool.base = s.mem.read64 pool.base := by simpa using eq 0 (by decide)
  have h1 := eq 8 (by decide)
  have h2 := eq 16 (by decide)
  have h3 := eq 24 (by decide)
  have h4 := eq 32 (by decide)
  have h5 := eq 40 (by decide)
  change BlsFpNeg.Words.mk (t.mem.read64 pool.base) (t.mem.read64 (pool.base+8#64))
      (t.mem.read64 (pool.base+16#64)) (t.mem.read64 (pool.base+24#64))
      (t.mem.read64 (pool.base+32#64)) (t.mem.read64 (pool.base+40#64)) = _
  rw [h0,h1,h2,h3,h4,h5]
  rfl

private theorem literal_unchanged {base : Word} {initial s t : State}
    (m : ScalarMemory base initial s)
    (frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a) :
    readLimbs t.mem (scalarLiteral base).base = readLimbs s.mem (scalarLiteral base).base := by
  have away (a : Word) (h : (workingStack initial).Contains a ∧ (scalarLiteral base).Contains a) :=
    m.constantAway a ⟨working_inside m.stackValid a h.1, h.2⟩
  have eq (off : Nat) (bound : off + 8 ≤ 32) := pool_word frame away m.constantValid off bound
  have h0 : t.mem.read64 (scalarLiteral base).base = s.mem.read64 (scalarLiteral base).base := by
    simpa using eq 0 (by decide)
  have h1 := eq 8 (by decide)
  have h2 := eq 16 (by decide)
  have h3 := eq 24 (by decide)
  unfold readLimbs
  rw [h0,h1,h2,h3]

theorem ScalarAuthority.after {base : Word} {initial s t : State} {events}
    (authority : ScalarAuthority base initial s)
    (doubleAway : ∀ op,
      (fullStack initial).Disjoint (BlsG1Double.Standard.ARM64.constantPool (doubleBase (scalarBase base)) op))
    (path : LinkedExecution (wrapperImageAt base) s events t) (sp : t.sp = s.sp)
    (frame : ∀ a, ¬ (workingStack initial).Contains a → t.mem.cells a = s.mem.cells a) :
    ScalarAuthority base initial t := by
  let m := authority.memory
  let c := authority.code
  have stack : outerStack t = outerStack s := by unfold outerStack; rw [sp]
  have restrict {r : Region} (apart : (fullStack initial).Disjoint r) : (workingStack initial).Disjoint r :=
    fun a hit => apart a ⟨working_inside m.stackValid a hit.1, hit.2⟩
  refine ⟨⟨m.stackValid, fun a h => path_read path a 1 (m.stackRead a h),
    fun a h => by rw [path_write path]; exact m.stackWrite a h,
    m.inputValid, m.inputAway, fun a h => path_read path a 1 (m.inputRead a h),
    m.constantValid, m.constantAway, fun a h => path_read path a 1 (m.constantRead a h),
    m.poolAway, m.oneAway, m.imageAway⟩, path.keeps_code authority.loaded, ?_, ?_, ?_⟩
  · refine ⟨fun i => path.keeps_code (c.doubleLoaded i), c.doubleValid,
      fun i => stack.symm ▸ c.doubleAway i, c.doublePoolValid, fun i => stack.symm ▸ c.doublePoolAway i,
      fun i a h => path_read path a 1 (c.doublePoolRead i a h), ?_, ?_,
      fun i => path.keeps_code (c.addLoaded i), c.addValid,
      fun i => stack.symm ▸ c.addAway i, c.addPoolValid, fun i => stack.symm ▸ c.addPoolAway i,
      fun i a h => path_read path a 1 (c.addPoolRead i a h), ?_, ?_,
      c.oneValid, stack.symm ▸ c.oneAway, fun a h => path_read path a 1 (c.oneRead a h), ?_⟩
    · intro op
      exact (pool_field frame (restrict (doubleAway op)) (c.doublePoolValid op)
        (by cases op <;> simp [BlsG1Double.Standard.ARM64.constantPool])).trans (c.doubleModulus op)
    · exact (pool_word frame (restrict (doubleAway .mul)) (c.doublePoolValid .mul) 48
        (by change 48 + 8 ≤ 56; decide)).trans c.doubleInverse
    · intro op
      exact (pool_field frame (restrict (m.poolAway op)) (c.addPoolValid op)
        (by cases op <;> simp [BlsG1Add.Standard.ARM64.constantPool])).trans (c.addModulus op)
    · exact (pool_word frame (restrict (m.poolAway .mul)) (c.addPoolValid .mul) 48
        (by change 48 + 8 ≤ 56; decide)).trans c.addInverse
    · exact (congrArg BlsFpNeg.Words.value (pool_field frame (restrict m.oneAway) c.oneValid
        (by change 48 ≤ 48; decide))).trans c.one
  · change ((t.sp &&& 15#64) == 0#64) = true
    rw [sp]
    exact authority.stackAligned
  · rw [literal_unchanged m frame]
    exact authority.scalar

end Crypto.BlsG1InSubgroup.ARM64
