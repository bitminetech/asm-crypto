import Proofs.X25519MulStandard.ARM64ColumnSchedule
import Proofs.X25519Mul.ProductLayout
import Proofs.X25519Add.ARM64Serial

namespace Crypto.X25519.Mul.Standard.ARM64


open Crypto.ARM64.Imported (runDecoded canWrite_writeSized)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.X25519.Add (B Word Words)
open Crypto.X25519.Add.ARM64 (leftWords rightWords)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word)

def StackWrite (m : Arm64.Memory) (stack : Word) : Prop :=
  ∀ i : Fin 8, m.canWrite (stack + BitVec.ofNat 64 (i.val * 8)) 8 = true

theorem write_columns_writable (stack : Word) (m : Arm64.Memory) (os vs : List Word)
    (w : StackWrite m stack) : StackWrite (writeColumns stack m os vs) stack := by
  induction os generalizing m vs with
  | nil => exact w
  | cons o os ih =>
    cases vs with
    | nil => exact w
    | cons v vs =>
      apply ih
      intro i
      rw [writable_after_word]
      exact w i

theorem register_words_preserved {s t : Arm64.State} (f : ColumnsFrame s t) :
    leftWords t = leftWords s ∧ rightWords t = rightWords s := by
  have r3 := f.regs.regs 3 (by decide)
  have r4 := f.regs.regs 4 (by decide)
  have r5 := f.regs.regs 5 (by decide)
  have r6 := f.regs.regs 6 (by decide)
  have r7 := f.regs.regs 7 (by decide)
  have r8 := f.regs.regs 8 (by decide)
  have r9 := f.regs.regs 9 (by decide)
  have r10 := f.regs.regs 10 (by decide)
  exact ⟨by unfold leftWords; congr 1, by unfold rightWords; congr 1⟩

theorem finalPair (s : Arm64.State) (align : s.spAligned = true) (permissions : StackWrite s.mem s.sp) :
    let t := runDecoded [.stp .W64 .x11 .x12 (.Offset .sp 48)] s
    t.mem = (s.mem.write64 (s.sp + 48) (readAccumulator s).low).write64 (s.sp + 56)
      (readAccumulator s).middle ∧ ColumnsFrame s t := by
  have w6 := permissions 6
  have w7 := permissions 7
  change s.mem.canWrite (s.sp + 48#64) 8 = true at w6
  change s.mem.canWrite (s.sp + 56#64) 8 = true at w7
  refine ⟨?_, ⟨Crypto.AES128CTR.ARM64.decoded_register_frame _ _ _ (by rfl), ?_, ?_⟩⟩ <;>
    simp (config := {decide := true}) [readAccumulator, runDecoded, Arm64.execInstWithSvc,
      Arm64.execStp, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.evalAddrMode,
      Arm64.AddrMode.baseReg, Arm64.Memory.writeSized, BitVec.add_assoc, align, w6, w7]

theorem top_words (acc : Accumulator) (v : Nat) (value : acc.value = v) (bound : v < B ^ 2) :
    acc.low = BitVec.ofNat 64 v ∧ acc.middle = BitVec.ofNat 64 (v / B) := by
  have lo := acc.low.isLt
  have mi := acc.middle.isLt
  have hi := acc.high.isLt
  simp only [Accumulator.value, B, Nat.reducePow] at value bound
  have zero : acc.high.toNat = 0 := by omega
  simp only [zero, Nat.mul_zero, Nat.add_zero] at value
  constructor <;> apply BitVec.eq_of_toNat_eq
  · change acc.low.toNat = v % (2 ^ 64)
    omega
  · change acc.middle.toNat = (v / (2 ^ 64)) % (2 ^ 64)
    omega

theorem stack_memory (m : Arm64.Memory) (stack : Word) (a b : Words) :
    ((writeColumns stack m (productSites.map Prod.fst) (normalizedProduct a b).1).write64
      (stack + 48) (productWord a b 6)).write64 (stack + 56) (productWord a b 7) =
        writeWords m stack (productWord a b) 8 := by
  rfl

set_option maxRecDepth 8192 in
theorem product_effect (s : Arm64.State) (small : (readAccumulator s).value = 0)
    (align : s.spAligned = true) (writable : StackWrite s.mem s.sp) :
    let t := runDecoded product s
    t.mem = writeWords s.mem s.sp (productWord (leftWords s) (rightWords s)) 8 ∧ ColumnsFrame s t := by
  have sitesWrite : ∀ q ∈ productSites, s.mem.canWrite (s.sp + q.1) 8 = true := by
    intro q has
    simp only [productSites, List.mem_cons, List.not_mem_nil, or_false] at has
    rcases has with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [writable 0, writable 1, writable 2, writable 3, writable 4, writable 5]
  let start := runDecoded (columnInstructions productSites) s
  have schedule := columns_schedule s productSites column_sites_safe
    (by rw [small]; decide) align sitesWrite
  dsimp only at schedule
  rw [column_values, small] at schedule
  obtain ⟨carry, _, frame, written⟩ := schedule
  have operands := register_words_preserved frame
  let mul := runDecoded (multiplyAccumulate .x6 .x10) start
  have row : columnValue start [(.x6,.x10)] = lastColumn (leftWords s) (rightWords s) := by
    have l := congrArg Words.high operands.1
    have r := congrArg Words.high operands.2
    change start.readReg64 .x6 = s.readReg64 .x6 at l
    change start.readReg64 .x10 = s.readReg64 .x10 at r
    simp [columnValue, lastColumn, leftWords, rightWords, l, r]
  have lastFit : (readAccumulator start).value + columnValue start [(.x6,.x10)] < B ^ 3 := by
    change (readAccumulator start).value = _ at carry
    rw [carry, row]
    exact (normalizedProduct_top (leftWords s) (rightWords s)).trans (by decide)
  obtain ⟨last, mf, mm⟩ := accumulate_column start [(.x6,.x10)]
    (by simp [leftRegisters, rightRegisters]) lastFit
  change (readAccumulator mul).value = _ at last
  rw [carry, row] at last
  have words := top_words (readAccumulator mul) _ last (normalizedProduct_top (leftWords s) (rightWords s))
  have totalFrame : ColumnsFrame s mul := frame.trans mf
  have totalMemory : mul.mem = _ := mm.trans written
  have lastWrite : StackWrite mul.mem mul.sp := by
    rw [totalFrame.stack, totalMemory]
    exact write_columns_writable _ _ _ _ writable
  have lastAlign : mul.spAligned = true := by
    unfold Arm64.State.spAligned at *
    rw [totalFrame.stack]
    exact align
  obtain ⟨result, finalFrame⟩ := finalPair mul lastAlign lastWrite
  simp only [product_phases, run_append]
  refine ⟨?_, totalFrame.trans finalFrame⟩
  rw [result, totalFrame.stack, totalMemory, words.1, words.2]
  exact stack_memory _ _ _ _

end Crypto.X25519.Mul.Standard.ARM64
