import Proofs.BlsG1Uncompress.ARMLocalMemory
import Proofs.BlsG1Uncompress.ARMOutput

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFp12Conjugate (copiedRegion copied_word)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem copied_words48 (m : Arm64.Memory) (target source : Address) (count offset : Nat)
    (fits : offset + 6 ≤ count) (small : 8 * count < 2 ^ 64) :
    readWords (BlsFp12Conjugate.copyWords m target source count)
      (target + BitVec.ofNat 64 (8 * offset)) =
    readWords m (source + BitVec.ofNat 64 (8 * offset)) := by
  have word (i : Fin 6) :
      (BlsFp12Conjugate.copyWords m target source count).read64
        (target + BitVec.ofNat 64 (8 * offset) + BitVec.ofNat 64 (8 * i.val)) =
      m.read64 (source + BitVec.ofNat 64 (8 * offset) + BitVec.ofNat 64 (8 * i.val)) := by
    have index := i.isLt
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]
    exact copied_word m target source count (offset + i.val) (by omega) small
  have h0 := word 0
  have h1 := word 1
  have h2 := word 2
  have h3 := word 3
  have h4 := word 4
  have h5 := word 5
  have first := show (BlsFp12Conjugate.copyWords m target source count).read64
      (target + BitVec.ofNat 64 (8 * offset)) =
      m.read64 (source + BitVec.ofNat 64 (8 * offset)) from by
    simpa using h0
  unfold readWords
  rw [first]
  congr 1

structure StoredOne (base : Address) (origin before out : State) (site : OneSite) (area : Region) : Prop where
  cursor : Cursor base origin out (site.offset + 36)
  value : (readWords out.mem area.base).value = 2 ^ 384 % BlsFpNeg.modulus
  frame : ∀ p, ¬area.Contains p → out.mem.cells p = before.mem.cells p

private theorem store_code (site : OneSite) : Checked site.offset site.code := by
  cases site <;> decide +kernel

private def keepPointers (i : Nat) : Bool := i == 19 || i == 20 || i == 21

private theorem store_registers (site : OneSite) :
    site.code.all (Crypto.AES128CTR.ARM64.preservesRegisters keepPointers) = true := by
  cases site <;> decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 3000000 in
theorem store_one_traced {base : Address} (c : Invocation base) {s : State} (site : OneSite)
    (cur : Cursor base c.cpu s site.offset) (ctx : Context base c.cpu s) (area : Region)
    (location : copiedRegion (site.dest s) 6 = area)
    (valid : area.Valid)
    (separate : area.Disjoint (literalArea base .one))
    (writable : ∀ p, area.Contains p → s.mem.canWrite p 1 = true) :
    ∃ out, LinkedExecution (imageAt base) s (copyOneEvents s.pc s.sp (literalArea base .one).base (site.dest s)) out ∧
      StoredOne base c.cpu s out site area := by
  have oneRegion : copiedRegion (literalArea base .one).base (2 * 3) = literalArea base .one := rfl
  have dest := congrArg Region.base location
  have ready : Crypto.BlsG2Add.ARM64.CopyReady s (literalArea base .one).base (site.dest s) 3 := by
    refine ⟨oneRegion.symm ▸ c.validLiteral .one, location.symm ▸ valid, ?_, ?_, ?_⟩
    · rw [location, oneRegion]
      exact separate
    · intro i
      exact caller_region_read _ _ (c.validLiteral .one) (fun p h => ctx.read p (c.readLiteral .one p h)) _ _
        (by change 8 * i.val + 8 ≤ 48; have bound := i.isLt; omega)
    · intro i
      change site.dest s = area.base at dest
      rw [dest]
      exact caller_region_write _ _ valid writable _ _
        (by
          have size := congrArg Region.bytes location
          change 48 = area.bytes at size
          rw [← size]
          have bound := i.isLt
          omega)
  have done := write_one site base s cur.pc ready
  obtain ⟨events, replay, run⟩ := wrapper_segment (store_code site) cur.pc (ctx.loaded .wrapper)
    (done.live.trans cur.live)
  have observed : events = copyOneEvents s.pc s.sp (literalArea base .one).base (site.dest s) :=
    (Crypto.BlsG2Neg.ARM64.replay_observes replay).trans (one_observations site base s cur.pc ready)
  rw [observed] at run
  have kept := decoded_register_frame keepPointers site.code s (store_registers site)
  refine ⟨_, run, ⟨⟨?_, done.stack.trans cur.stack,
    (kept.regs 19 (by decide)).trans cur.inputPointer,
    (kept.regs 20 (by decide)).trans cur.outputPointer,
    (kept.regs 21 (by decide)).trans cur.header, done.live.trans cur.live⟩, ?_, ?_⟩⟩
  · rw [done.pc, cur.pc, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 site.offset + BitVec.ofNat 64 36) = _
    rw [← BitVec.ofNat_add]
  · change site.dest s = area.base at dest
    rw [done.memory, ← dest]
    have copied := copied_words48 s.mem (site.dest s) (literalArea base .one).base 6 0 (by decide) (by decide)
    simp only [Nat.mul_zero, BitVec.add_zero] at copied
    rw [copied, ctx.literal_words c .one (Nat.le_refl 48)]
    exact c.constants.one
  · intro p outside
    exact done.outside p (by rw [location]; exact outside)

theorem store_one {base : Address} (c : Invocation base) {s : State} (site : OneSite)
    (cur : Cursor base c.cpu s site.offset) (ctx : Context base c.cpu s) (area : Region)
    (location : copiedRegion (site.dest s) 6 = area)
    (valid : area.Valid)
    (separate : area.Disjoint (literalArea base .one))
    (writable : ∀ p, area.Contains p → s.mem.canWrite p 1 = true) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ StoredOne base c.cpu s out site area := by
  obtain ⟨out, path, result⟩ := store_one_traced c site cur ctx area location valid separate writable
  exact ⟨out, _, path, result⟩

end Crypto.BlsG1Uncompress.ARM64
