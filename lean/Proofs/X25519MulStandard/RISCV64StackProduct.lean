import Proofs.X25519MulStandard.RISCV64ColumnSchedule
import Proofs.X25519MulStandard.ARM64StackProduct
import Proofs.X25519Add.RISCV64Serial

namespace Crypto.X25519.Mul.Standard.RISCV64


open Crypto.RISCV64 (CPU Reg Addr Memory)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add (Word Words B)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.HMACSHA256.ARM64 (writeWords)

def productSites : List (Word × Products) :=
  [(0, [(13,17)]), (8, [(13,10),(14,17)]), (16, [(13,11),(14,10),(15,17)]),
   (24, [(13,28),(14,11),(15,10),(16,17)]), (32, [(14,28),(15,11),(16,10)]), (40, [(15,28),(16,11)])]

def columnInstructions (sites : List (Word × Products)) : List Op :=
  sites.flatMap (fun (off, pairs) => column off pairs)

theorem product_phases : product = columnInstructions productSites ++ multiplyAccumulate 16 28 ++
    [saveStack 29 48, saveStack 30 56] := by rfl

def leftWords (s : CPU) : Words := ⟨s.reg 13,s.reg 14,s.reg 15,s.reg 16⟩

def rightWords (s : CPU) : Words := ⟨s.reg 17,s.reg 10,s.reg 11,s.reg 28⟩

theorem column_values (s : CPU) :
    productSites.map (fun site => columnValue s site.2) = loColumns (leftWords s) (rightWords s) := by
  simp [productSites, loColumns, columnValue, leftWords, rightWords, Nat.add_assoc]

def ColumnSiteSafe (site : Word × Products) : Prop := site.2.length ≤ 4 ∧ Regular site.2

theorem column_sites_safe (site : Word × Products) (has : site ∈ productSites) : ColumnSiteSafe site := by
  simp only [productSites, List.mem_cons, List.not_mem_nil, or_false] at has
  rcases has with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ColumnSiteSafe, Regular, Products, leftOperands, rightOperands]

set_option maxRecDepth 8192 in
theorem columns_schedule (s : CPU) (sites : List (Word × Products))
    (safe : ∀ q ∈ sites, ColumnSiteSafe q) (small : (readAccumulator s).value < B ^ 2) :
    let arithmetic := normalized (sites.map (fun site => columnValue s site.2)) (readAccumulator s).value
    let t := execute (columnInstructions sites) s
    (readAccumulator t).value = arithmetic.2 ∧ (readAccumulator t).value < B ^ 2 ∧
      Kept s t ∧ t.mem = ARM64.writeColumns (s.reg 2) s.mem (sites.map Prod.fst) arithmetic.1 := by
  induction sites generalizing s with
  | nil => exact ⟨rfl, small, fun _ _ => rfl, rfl⟩
  | cons q tail ih =>
    obtain ⟨off,ps⟩ := q
    have current := safe (off,ps) List.mem_cons_self
    let m := execute (column off ps) s
    obtain ⟨carry, less, frame, store⟩ := column_effect s off ps current.2 current.1 small
    change (readAccumulator m).value = _ at carry
    change (readAccumulator m).value < _ at less
    change Kept s m at frame
    change m.mem = _ at store
    have remSafe : ∀ q ∈ tail, ColumnSiteSafe q := fun q hit => safe q (List.mem_cons_of_mem _ hit)
    have columnsAgree : tail.map (fun q => columnValue m q.2) =
        tail.map (fun q => columnValue s q.2) := by
      apply List.map_congr_left
      intro q hit
      exact values_preserved frame (remSafe q hit).2
    have rest := ih m remSafe less
    dsimp only at rest
    rw [columnsAgree, carry] at rest
    obtain ⟨result, resultBound, keeps, memory⟩ := rest
    simp only [columnInstructions, List.flatMap_cons, execute_append, List.map_cons, normalized, ARM64.writeColumns]
    refine ⟨result, resultBound, frame.trans keeps, ?_⟩
    change (execute (columnInstructions tail) m).mem = _
    rw [memory, store, frame 2 (by decide)]

theorem input_words_held {s t : CPU} (f : Kept s t) :
    leftWords t = leftWords s ∧ rightWords t = rightWords s := by
  have r13 : t.reg 13#5 = s.reg 13#5 := f 13 (by decide)
  have r14 : t.reg 14#5 = s.reg 14#5 := f 14 (by decide)
  have r15 : t.reg 15#5 = s.reg 15#5 := f 15 (by decide)
  have r16 : t.reg 16#5 = s.reg 16#5 := f 16 (by decide)
  have r17 : t.reg 17#5 = s.reg 17#5 := f 17 (by decide)
  have r10 : t.reg 10#5 = s.reg 10#5 := f 10 (by decide)
  have r11 : t.reg 11#5 = s.reg 11#5 := f 11 (by decide)
  have r28 : t.reg 28#5 = s.reg 28#5 := f 28 (by decide)
  exact ⟨by simp [leftWords, r13,r14,r15,r16], by simp [rightWords, r17,r10,r11,r28]⟩

private def stackTail : List Op := [saveStack 29 48, saveStack 30 56]

private theorem stack_tail (s : CPU) :
    let t := execute stackTail s
    t.mem = (s.mem.write64 (s.reg 2 + 48) (readAccumulator s).low).write64
      (s.reg 2 + 56) (readAccumulator s).middle ∧ Kept s t := by
  refine ⟨?_, ?_⟩
  · simp only [stackTail, saveStack, execute, List.foldl_cons, List.foldl_nil,
      Crypto.X25519.Add.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
      Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_write, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_write, readAccumulator]
  · intro r _
    simp only [stackTail, saveStack, execute, List.foldl_cons, List.foldl_nil,
      Crypto.X25519.Add.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]

attribute [local irreducible] execute

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
theorem product_effect (s : CPU) (small : (readAccumulator s).value = 0) :
    let t := execute product s
    t.mem = writeWords s.mem (s.reg 2) (productWord (leftWords s) (rightWords s)) 8 ∧ Kept s t := by
  let start := execute (columnInstructions productSites) s
  have schedule := columns_schedule s productSites column_sites_safe (by rw [small]; decide)
  dsimp only at schedule
  rw [column_values, small] at schedule
  obtain ⟨carry, _, frame, written⟩ := schedule
  have operands := input_words_held frame
  let last := execute (multiplyAccumulate 16 28) start
  have lastValue : columnValue start [(16,28)] = lastColumn (leftWords s) (rightWords s) := by
    have l := congrArg Words.high operands.1
    have r := congrArg Words.high operands.2
    change start.reg 16#5 = s.reg 16#5 at l
    change start.reg 28#5 = s.reg 28#5 at r
    simp [columnValue, lastColumn, leftWords, rightWords]
    rw [l,r]
  have lastFit : (readAccumulator start).value + columnValue start [(16,28)] < B ^ 3 := by
    change (readAccumulator start).value = _ at carry
    rw [carry, lastValue]
    exact (normalizedProduct_top (leftWords s) (rightWords s)).trans (by decide)
  obtain ⟨total, lastFrame, lastMem⟩ := accumulate_column start [(16,28)]
    (by simp [Regular, leftOperands, rightOperands]) lastFit
  change (readAccumulator last).value = _ at total
  rw [carry, lastValue] at total
  have words := ARM64.top_words (readAccumulator last) _ total (normalizedProduct_top (leftWords s) (rightWords s))
  have mem : last.mem = _ := lastMem.trans written
  have held : Kept s last := frame.trans lastFrame
  rw [show product = columnInstructions productSites ++ multiplyAccumulate 16 28 ++ stackTail from product_phases]
  simp only [execute_append]
  have tail := stack_tail last
  refine ⟨?_, held.trans tail.2⟩
  have writtenTail := tail.1
  rw [mem, held 2 (by decide), words.1, words.2] at writtenTail
  exact writtenTail.trans (ARM64.stack_memory _ _ _ _)

end Crypto.X25519.Mul.Standard.RISCV64
