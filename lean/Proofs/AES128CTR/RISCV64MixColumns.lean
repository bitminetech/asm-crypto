import Proofs.AES128CTR.RISCV64MixLoop
import Proofs.AES128CTR.RISCV64SboxScratch

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.ARM64.Imported (region_store_delta write64_cells_outside)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

private def load (dst base : Reg) (offset : BitVec 64) (width : Nat := 4) : Op :=
  scalar (.load .double dst base offset) width

private def xor (dst left right : Reg) (width : Nat := 4) : Op :=
  scalar (.xor dst left right) width

def mixColumnTop : Op := load 31 10 56

def mixColumnLaneCode (i : Fin 8) : List Op :=
  (#v[[load 5 2 0 2, xor 5 5 31],
      [load 6 2 8 2, load 7 10 0, xor 6 6 7, xor 6 6 31],
      [load 7 2 16 2, load 28 10 8, xor 7 7 28],
      [load 28 2 24 2, load 29 10 16, xor 28 28 29, xor 28 28 31],
      [load 29 2 32 2, load 30 10 24, xor 29 29 30, xor 29 29 31],
      [load 30 2 40 2, load 13 10 32 2, xor 30 30 13],
      [load 13 2 48 2, load 14 10 40 2, xor 13 13 14 2],
      [load 14 2 56 2, load 15 10 48 2, xor 14 14 15 2]]).get i

def mixColumnArithmetic : List Op := mixColumnTop :: (List.finRange 8).flatMap mixColumnLaneCode

def mixResultRegister (i : Fin 8) : Reg := (#v[5#5, 6#5, 7#5, 28#5, 29#5, 30#5, 13#5, 14#5]).get i

private def mixColumnExtra (i : Fin 8) : Reg := (#v[5#5, 7#5, 28#5, 29#5, 30#5, 13#5, 14#5, 15#5]).get i

private def mixLaneCodeWidth (i : Fin 8) : Nat := (#v[6, 14, 10, 14, 14, 8, 6, 6]).get i

def mixColumnStoreOp (i : Fin 8) : Op :=
  scalar (.store .double (mixResultRegister i) 10 (BitVec.ofNat 64 (8 * i.val))) (if i.val < 6 then 4 else 2)

def mixColumnStores : List Op := (List.finRange 8).map mixColumnStoreOp
def mixColumnCode : List Op := mixColumnArithmetic ++ mixColumnStores

set_option maxRecDepth 8192 in
theorem mix_columns_code_bound :
    (mixInstructions.drop 1)[126]?.bind decodeChunk = some (mixColumnGate 0x70#64) ∧
    (((mixInstructions.drop 1).drop 127).take 27).mapM decodeChunk = some mixColumnArithmetic ∧
    (((mixInstructions.drop 1).drop 154).take 8).mapM decodeChunk = some mixColumnStores := by
  decide +kernel

def keepsMixColumnRegister (r : Reg) : Prop :=
  r ≠ 5#5 ∧ r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 28#5 ∧ r ≠ 29#5 ∧ r ≠ 30#5 ∧
    r ≠ 13#5 ∧ r ≠ 14#5 ∧ r ≠ 15#5 ∧ r ≠ 31#5

private theorem mix_column_lane_keep (i : Fin 8) (r : Reg)
    (keep : keepsMixColumnRegister r ∨ r = 31#5) :
    r ≠ mixResultRegister i ∧ r ≠ mixColumnExtra i := by
  rcases keep with keep | rfl
  · obtain ⟨a, b, c, d, e, f, g, h, i', _⟩ := keep
    fin_cases i <;>
      simp [mixResultRegister, mixColumnExtra, Vector.get, a, b, c, d, e, f, g, h, i']
  · fin_cases i <;> decide +kernel

private theorem mix_earlier_result_kept (i j : Fin 8) (earlier : i < j) :
    mixResultRegister i ≠ mixResultRegister j ∧ mixResultRegister i ≠ mixColumnExtra j := by
  fin_cases i <;> fin_cases j <;> revert earlier <;> decide +kernel

private theorem mix_column_lane_effect (s : CPU) (i : Fin 8) (top : s.reg 31#5 = mixPlanes s 10#5 7) :
    let out := runDecoded (mixColumnLaneCode i) s
    out.reg (mixResultRegister i) = xorPlanes (mixPlanes s 2#5) (timesX (mixPlanes s 10#5)) i ∧
    (∀ r, r ≠ mixResultRegister i → r ≠ mixColumnExtra i → out.reg r = s.reg r) ∧
    out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 (mixLaneCodeWidth i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · fin_cases i <;>
      simp (config := {decide := true}) [mixColumnLaneCode, mixResultRegister, load, xor, runDecoded, scalar, Op.step,
        Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
        top, mixLaneAddress, mixPlanes, timesX, xorPlanes, Vector.get] <;> ac_rfl
  · intro r result extra
    by_cases zero : r = 0#5
    · subst r
      fin_cases i <;> rfl
    · fin_cases i <;> simp [mixResultRegister, mixColumnExtra, Vector.get] at result extra <;>
        simp [mixColumnLaneCode, load, xor, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
          Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
          Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Vector.get, zero, result, extra]
  · fin_cases i <;> rfl
  · fin_cases i <;>
      simp [mixColumnLaneCode, mixLaneCodeWidth, load, xor, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Vector.get, BitVec.add_assoc]

private theorem mix_column_lane_sequence (s : CPU) (indices : List (Fin 8))
    (ordered : indices.Pairwise (· < ·)) (top : s.reg 31#5 = mixPlanes s 10#5 7) :
    let out := runDecoded (indices.flatMap mixColumnLaneCode) s
    (∀ i ∈ indices, out.reg (mixResultRegister i) = xorPlanes (mixPlanes s 2#5) (timesX (mixPlanes s 10#5)) i) ∧
    (∀ r, (∀ i ∈ indices, r ≠ mixResultRegister i ∧ r ≠ mixColumnExtra i) → out.reg r = s.reg r) ∧
    out.mem = s.mem ∧ out.pc = s.pc + BitVec.ofNat 64 ((indices.map mixLaneCodeWidth).sum) := by
  induction indices generalizing s with
  | nil => exact ⟨fun _ h => (List.not_mem_nil h).elim, fun _ _ => rfl, rfl, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := runDecoded (mixColumnLaneCode i) s
    obtain ⟨value, regs, mem, pc⟩ := mix_column_lane_effect s i top
    have keep (r : Reg) (stable : keepsMixColumnRegister r ∨ r = 31#5) : next.reg r = s.reg r :=
      regs r (mix_column_lane_keep i r stable).1 (mix_column_lane_keep i r stable).2
    have data : mixPlanes next 10#5 = mixPlanes s 10#5 := by
      unfold mixPlanes
      rw [mem, keep _ (Or.inl (by unfold keepsMixColumnRegister; decide))]
    have scratch : mixPlanes next 2#5 = mixPlanes s 2#5 := by
      unfold mixPlanes
      rw [mem, keep _ (Or.inl (by unfold keepsMixColumnRegister; decide))]
    have top' : next.reg 31#5 = mixPlanes next 10#5 7 := by rw [keep _ (Or.inr rfl), data, top]
    obtain ⟨values, stable, memory, cursor⟩ := ih next (List.pairwise_cons.mp ordered).2 top'
    simp only [List.flatMap_cons, run_append, List.map_cons, List.sum_cons]
    refine ⟨?_, ?_, memory.trans mem, ?_⟩
    · intro j belongs
      rcases List.mem_cons.mp belongs with rfl | inTail
      · exact (stable _ (fun j h => mix_earlier_result_kept _ j ((List.pairwise_cons.mp ordered).1 j h))).trans value
      · rw [values j inTail, scratch, data]
    · intro r apart
      have own := apart i (List.mem_cons_self ..)
      exact (stable r (fun j h => apart j (List.mem_cons_of_mem i h))).trans (regs r own.1 own.2)
    · rw [cursor, pc, BitVec.ofNat_add, BitVec.add_assoc]

private theorem mix_column_shape (s : CPU) :
    runDecoded mixColumnArithmetic s = runDecoded ((List.finRange 8).flatMap mixColumnLaneCode) (mixColumnTop.step s) := by
  simp only [mixColumnArithmetic, runDecoded, List.foldl_cons]

private theorem mix_column_order : (List.finRange 8).Pairwise (· < ·) := by decide +kernel

private theorem mix_column_total : BitVec.ofNat 64 ((List.finRange 8).map mixLaneCodeWidth).sum = 78#64 := by
  decide +kernel

attribute [local irreducible] runDecoded in
set_option maxRecDepth 8192 in
private theorem mix_columns_arithmetic (s : CPU) :
    let out := runDecoded mixColumnArithmetic s
    (∀ i, out.reg (mixResultRegister i) = xorPlanes (mixPlanes s 2#5) (timesX (mixPlanes s 10#5)) i) ∧
    (∀ r, keepsMixColumnRegister r → out.reg r = s.reg r) ∧
    out.mem = s.mem ∧ out.pc = s.pc + 82#64 := by
  let ready := mixColumnTop.step s
  have prep : ready = (s.advance 4).put 31#5 (mixPlanes s 10#5 7) := rfl
  have same (r : Reg) (apart : r ≠ 31#5) : ready.reg r = s.reg r := by
    rw [prep]
    by_cases zero : r = 0#5
    · subst r
      rfl
    · simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.CPU.advance, zero, apart]
      rfl
  have data : mixPlanes ready 10#5 = mixPlanes s 10#5 := by
    unfold mixPlanes
    rw [same _ (by decide)]
    rfl
  have scratch : mixPlanes ready 2#5 = mixPlanes s 2#5 := by
    unfold mixPlanes
    rw [same _ (by decide)]
    rfl
  have top : ready.reg 31#5 = mixPlanes ready 10#5 7 := by
    rw [data, prep]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  obtain ⟨values, regs, mem, pc⟩ := mix_column_lane_sequence ready (List.finRange 8) mix_column_order top
  dsimp only
  rw [mix_column_shape]
  change (∀ i, (runDecoded _ ready).reg (mixResultRegister i) = _) ∧
    (∀ r, keepsMixColumnRegister r → (runDecoded _ ready).reg r = _) ∧
    (runDecoded _ ready).mem = s.mem ∧ (runDecoded _ ready).pc = _
  refine ⟨?_, ?_, mem, ?_⟩
  · intro i
    exact (values i (List.mem_finRange i)).trans (by rw [data, scratch])
  · intro r keep
    exact (regs r (fun i _ => mix_column_lane_keep i r (Or.inl keep))).trans
      (same _ keep.2.2.2.2.2.2.2.2.2)
  · rw [pc, mix_column_total]
    change s.pc + 4#64 + _ = _
    rw [BitVec.add_assoc]
    rfl

private def mixColumnRegisterValues (s : CPU) : Planes 64 := fun i => s.reg (mixResultRegister i)

private theorem mix_column_store_sequence (s : CPU) (indices : List (Fin 8)) :
    let out := runDecoded (indices.map mixColumnStoreOp) s
    out.mem = writeLanes s.mem (s.reg 10#5) (mixColumnRegisterValues s) indices ∧ out.regs = s.regs ∧
    out.pc = s.pc + BitVec.ofNat 64 ((indices.map fun i => if i.val < 6 then 4 else 2).sum) := by
  induction indices generalizing s with
  | nil => exact ⟨rfl, rfl, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := (mixColumnStoreOp i).step s
    obtain ⟨mem, regs, pc⟩ := ih next
    have same : next.regs = s.regs := rfl
    have cursor : next.pc = s.pc + BitVec.ofNat 64 (if i.val < 6 then 4 else 2) := by
      unfold next mixColumnStoreOp scalar Op.step Crypto.Poly1305.RISCV64.scalar Crypto.Poly1305.RISCV64.Op.step
        Crypto.ChaCha20.RISCV64.Op.step Crypto.HMACSHA256.RISCV64.Op.step Crypto.RISCV64.Instruction.step
      rfl
    change (runDecoded (tail.map mixColumnStoreOp) next).mem = _ ∧
      (runDecoded (tail.map mixColumnStoreOp) next).regs = s.regs ∧
      (runDecoded (tail.map mixColumnStoreOp) next).pc = _
    refine ⟨?_, regs.trans same, ?_⟩
    · rw [mem]
      rfl
    · rw [pc, cursor, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

private theorem mix_column_store_frame (m : Crypto.RISCV64.Memory) (base : BitVec 64)
    (values : Planes 64) (indices : List (Fin 8)) (p : BitVec 64) (outside : 64 ≤ (p - base).toNat) :
    (writeLanes m base values indices).cells p = m.cells p := by
  induction indices generalizing m with
  | nil => rfl
  | cons i tail ih =>
    have separated : 8 ≤ (p - mixLaneAddress base i).toNat :=
      region_store_delta _ _ _ _ _ (by have := i.isLt; omega) outside
    exact (ih (m.write64 (mixLaneAddress base i) (values i))).trans
      (write64_cells_outside _ _ _ _ separated)

set_option maxRecDepth 8192 in
theorem mix_columns_effect (s : CPU) :
    let out := runDecoded mixColumnCode s
    mixPlanes out 10#5 = xorPlanes (mixPlanes s 2#5) (timesX (mixPlanes s 10#5)) ∧
    (∀ r, keepsMixColumnRegister r → out.reg r = s.reg r) ∧ out.pc = s.pc + 110#64 ∧
    (∀ p, 64 ≤ (p - s.reg 10#5).toNat → out.mem.cells p = s.mem.cells p) := by
  let computed := runDecoded mixColumnArithmetic s
  obtain ⟨values, registers, memory, cursor⟩ := mix_columns_arithmetic s
  obtain ⟨written, kept, advanced⟩ := mix_column_store_sequence computed (List.finRange 8)
  have stable (r : Reg) : (runDecoded mixColumnStores computed).reg r = computed.reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show (runDecoded mixColumnStores computed).regs = computed.regs from kept]
  have data : computed.reg 10#5 = s.reg 10#5 := registers _ (by unfold keepsMixColumnRegister; decide)
  dsimp only [mixColumnCode]
  rw [run_append]
  refine ⟨?_, fun r allow => (stable r).trans (registers r allow), ?_, ?_⟩
  · funext i
    unfold mixPlanes
    rw [stable, show (runDecoded mixColumnStores computed).mem = _ from written, write_lanes_agree]
    have atLane := writeWords_word computed.mem (computed.reg 10#5)
      (fun j => mixColumnRegisterValues computed (Fin.ofNat 8 j)) 8 i.val i.isLt (by decide)
    have normalized : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    dsimp only at atLane
    rw [normalized] at atLane
    exact atLane.trans (values i)
  · rw [show (runDecoded mixColumnStores computed).pc = _ from advanced, cursor, BitVec.add_assoc]
    rfl
  · intro p outside
    rw [show (runDecoded mixColumnStores computed).mem = _ from written, data, memory]
    exact mix_column_store_frame _ _ _ _ p outside

theorem mix_rows_columns_ref (planes : Planes 64) :
    xorPlanes (fun i => rowScratchValue (planes i)) (timesX (fun i => rowDataValue true (planes i))) =
      mixColumns (fun i => shiftRowsPlane (planes i)) := by
  funext i
  let shifted : Planes 64 := fun j => shiftRowsPlane (planes j)
  let rotated : Planes 64 := fun j => rotateOne (shifted j)
  have diffs : (fun j => rowDataValue true (planes j)) = xorPlanes shifted rotated := rfl
  rw [diffs]
  change (rotated i ^^^ rotateTwo (xorPlanes shifted rotated i)) ^^^ timesX (xorPlanes shifted rotated) i =
    (timesX (xorPlanes shifted rotated) i ^^^ rotated i) ^^^ rotateTwo (xorPlanes shifted rotated i)
  ac_rfl

end Crypto.AES128CTR.RISCV64
