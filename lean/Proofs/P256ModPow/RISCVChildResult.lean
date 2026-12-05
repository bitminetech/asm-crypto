import Proofs.P256ModPow.RISCVChildRegions
import Proofs.Poly1305.RISCV64AeadGatePath
import EthLib.Base.Proofs.ByteOrder

namespace Crypto.P256.ModPow.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Poly1305.RISCV64 (execute_keeps_register align_link)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.P256.ModMul.RISCV64 (computed_output restore_saved save_outside saveRegs savedMemory)
open EthLib.Base.ByteOrder (ofLE ofLE_toLE toLE)

def ProductSite.out (site : ProductSite) (s : CPU) : CPU :=
  Crypto.Poly1305.RISCV64.execute Crypto.P256.ModMul.RISCV64.program (site.callee s)

structure RoundProduct (site : ProductSite) (s t : CPU) : Prop where
  pc : t.pc = s.pc + 12#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 9
  exponent : t.reg 18 = s.reg 18
  table : t.reg 19 = s.reg 19
  counter : t.reg 20 = s.reg 20
  value : accumulator t =
    Crypto.P256.ModMul.referenceValue (modulus s) (accumulator s) (readLimbs s.mem (site.operandSlot s).base).value
  frame : ∀ p, ¬(nestedStack s).Contains p → ¬(resultSlot s).Contains p → t.mem.cells p = s.mem.cells p

theorem ref_bound (m a b : Nat) (positive : 0 < m) :
    Crypto.P256.ModMul.referenceValue m a b < m := by
  unfold Crypto.P256.ModMul.referenceValue
  let z : Int := (a : Int) * (b : Int) * Crypto.P256.ModMul.radix.gcdA m
  exact (Int.toNat_lt (Int.emod_nonneg z (by exact_mod_cast positive.ne'))).mpr
    (Int.emod_lt_of_pos z (by exact_mod_cast positive))

private theorem word_length (w : Words) : ofLE (toLE 32 w.value) = w.value := by
  rw [ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem limbs_written (m : Arm64.Memory) (p : Addr) (w : Words) :
    readLimbs (writeLimbs m p w) p = w := by
  have words (i : Fin 4) := writeWords_word m p (wordAt w) 4 i.val i.isLt (by decide)
  have first := words 0
  rw [show BitVec.ofNat 64 (8 * (0 : Fin 4).val) = 0#64 by rfl, BitVec.add_zero] at first
  have second : (writeLimbs m p w).read64 (p + 8#64) = w.midLow := words 1
  have third : (writeLimbs m p w).read64 (p + 16#64) = w.midHigh := words 2
  have fourth : (writeLimbs m p w).read64 (p + 24#64) = w.high := words 3
  unfold readLimbs
  rw [second, third, fourth]
  unfold writeLimbs
  rw [first]
  cases w
  rfl

private theorem site_keeps (site : ProductSite) (s : CPU) (r : Reg) (live : r ≠ 1#5)
    (d : r ≠ 10#5) (a : r ≠ 11#5) (b : r ≠ 12#5) (c : r ≠ 13#5) :
    (site.callee s).reg r = s.reg r := by
  have form : site.callee s = { (site.prepared s).put 1 ((site.prepared s).pc + 4#64) with
      pc := (site.prepared s).pc + site.displacement } := rfl
  rw [form]
  change ((site.prepared s).put 1 ((site.prepared s).pc + 4#64)).reg r = _
  by_cases zero : r = (0 : Reg)
  · subst r
    exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · rw [Crypto.RISCV64.reg_put, if_neg zero, if_neg (show r ≠ (1 : Reg) from live)]
    exact (site.prepare_effect s).kept r d a b c

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem ProductSite.product_effect (site : ProductSite) {base : Addr} {s : CPU}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) (ready : RoundReady s)
    (even : (s.pc + 12#64).toNat % 2 = 0) : RoundProduct site s (site.out s) := by
  let t := site.callee s
  let out := site.out s
  let bind := site.child_binding pc
  have args := bind.operands ready
  let geo := bind.footprints ready.geometry
  let known := bind.values ready.geometry
  obtain ⟨word, exactOut⟩ := computed_output t args
  have effect : Crypto.P256.ModMul.RISCV64.SerialResult t out word := exactOut
  obtain ⟨_, link, stack, dest, _, _, _, mem⟩ := site.enters s base pc
  have joined : out.reg 2 = s.reg 2 := effect.stack.trans stack
  have ptr : (resultSlot out).base = (resultSlot s).base := by
    rw [result_slot_base, result_slot_base, joined]
  have save (slot : Reg × Nat) (h : slot ∈ saveRegs.zipIdx)
      (live : slot.1 ≠ 1#5) (d : slot.1 ≠ 10#5) (a : slot.1 ≠ 11#5)
      (b : slot.1 ≠ 12#5) (c : slot.1 ≠ 13#5) : out.reg slot.1 = s.reg slot.1 :=
    (restore_saved t out word geo effect slot h).trans (site_keeps site s slot.1 live d a b c)
  have keptCounter : out.reg 20 = t.reg 20 := by
    exact execute_keeps_register _ _ _ (by decide +kernel)
  have wrote := effect.memory
  rw [dest, ← result_slot_base] at wrote
  refine ⟨?_, joined, save (9, 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    save (18, 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    save (19, 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    keptCounter.trans (site_keeps site s 20 (by decide) (by decide) (by decide) (by decide) (by decide)), ?_, ?_⟩
  · rw [effect.pc, link]
    exact align_link _ even
  · change (readLimbs out.mem (resultSlot out).base).value = _
    rw [ptr, wrote, limbs_written]
    let m := readLimbs s.mem (tableRegion s).base
    let a := readLimbs s.mem (resultSlot s).base
    let b := readLimbs s.mem (site.operandSlot s).base
    have bounded := (ref_bound m.value a.value b.value ready.modulo.positive).trans m.value_lt
    change _ < 256 ^ 32 at bounded
    have encoded := effect.functional
    rw [known.table, known.lhs, known.rhs, Crypto.P256.ModMul.referenceBytes,
      word_length m, word_length a, word_length b] at encoded
    have decoded := congrArg ofLE encoded
    rw [word_length word, ofLE_toLE, Nat.mod_eq_of_lt bounded] at decoded
    exact decoded
  · intro p awayStack awayOutput
    rw [wrote, writeLimbs]
    have delta : 8 * 4 ≤ (p - (resultSlot s).base).toNat :=
      caller_outside_delta _ ready.geometry.result_valid p awayOutput
    have afterWrite := writeWords_outside (savedMemory t) (resultSlot s).base (wordAt word) 4 p delta
    have afterSaves := save_outside t geo.stack p (by rwa [bind.stack])
    have unchanged : t.mem.cells p = s.mem.cells p := congrArg (fun m : Arm64.Memory => m.cells p) mem
    exact afterWrite.trans (afterSaves.trans unchanged)

end Crypto.P256.ModPow.RISCV64
