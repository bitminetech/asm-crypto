import Proofs.X25519MulStandard.X86Columns
import Proofs.X25519MulStandard.ARM64ColumnStep
import Proofs.X86_64.PhaseSwitch
import Proofs.Poly1305.X86BlockTail
import Proofs.Poly1305.X86AeadEffects

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append save_word_effect step_mov)
open Crypto.X25519.Add (Word B)

abbrev Products := List (Nat × Nat)

def columnValue (s : Cpu) (pairs : Products) : Nat :=
  pairs.foldr (fun (i,j) n => (leftWord s i).toNat * (rightWord s j).toNat + n) 0

theorem columnValue_frame {s t : Cpu} (frame : ColumnFrame s t) (products : Products) :
    columnValue t products = columnValue s products := by
  simp only [columnValue, leftWord, rightWord, frame.memory, frame.left, frame.right]

theorem accumulate_column (s : Cpu) (pairs : Products) (live : s.ms = none)
    (fit : (readAccumulator s).value + columnValue s pairs < B ^ 3) :
    let t := execute (pairs.flatMap (fun (i,j) => multiplyAccumulate i j)) s
    (readAccumulator t).value = (readAccumulator s).value + columnValue s pairs ∧ ColumnFrame s t := by
  induction pairs generalizing s with
  | nil => exact ⟨by simp [columnValue, execute], ⟨rfl, rfl, rfl, rfl, rfl, live⟩⟩
  | cons pair tail ih =>
    obtain ⟨i,j⟩ := pair
    let m := execute (multiplyAccumulate i j) s
    obtain ⟨exactAcc, same⟩ := multiply_accumulate_effect s i j live
    have next : (readAccumulator m).value =
        (readAccumulator s).value + (leftWord s i).toNat * (rightWord s j).toNat := by
      change readAccumulator m = _ at exactAcc
      rw [exactAcc]
      apply accumulate_no_wrap
      simp only [columnValue, List.foldr_cons] at fit
      omega
    have count := columnValue_frame same tail
    have nextFit : (readAccumulator m).value + columnValue m tail < B ^ 3 := by
      rw [next, count]
      simpa [columnValue, Nat.add_assoc] using fit
    obtain ⟨result, frame⟩ := ih m same.live nextFit
    rw [List.flatMap_cons, execute_append]
    refine ⟨?_, same.trans frame⟩
    rw [result, next, count]
    simp [columnValue, Nat.add_assoc]

theorem columnValue_le (s : Cpu) (pairs : Products) :
    columnValue s pairs ≤ pairs.length * B ^ 2 := by
  induction pairs with
  | nil => simp [columnValue]
  | cons pair tail h =>
    obtain ⟨i,j⟩ := pair
    have prod : (leftWord s i).toNat * (rightWord s j).toNat < B * B :=
      Nat.mul_lt_mul_of_lt_of_lt (leftWord s i).isLt (rightWord s j).isLt
    simp only [columnValue, List.foldr_cons, List.length_cons, B, Nat.reducePow] at h ⊢
    simp only [B, Nat.reducePow] at prod
    omega

structure ColumnStoreFrame (s t : Cpu) (address data : Word) : Prop where
  memory : t.mem = s.mem.writeSize .q address data
  stack : t.regs.get .rsp = s.regs.get .rsp
  left : t.regs.get .rsi = s.regs.get .rsi
  right : t.regs.get .rcx = s.regs.get .rcx
  target : t.regs.get .rdi = s.regs.get .rdi
  live : t.ms = none

theorem step_clear (s : Cpu) (r : GPR) (live : s.ms = none) :
    let t := step (zeroRegister r) s
    t.regs = s.regs.set r 0 ∧ t.mem = s.mem ∧ t.ms = none ∧ t.rip = s.rip + 3#64 := by
  dsimp only
  rw [zeroRegister, step_xor_reg_reg .d _ _ live]
  simp only [BitVec.xor_self, live, and_self]
  exact ⟨rfl, trivial⟩

theorem step_move (s : Cpu) (d r : GPR) (live : s.ms = none) :
    step (Crypto.X25519.MulA24.X86_64.mov d r) s =
      {s with regs := s.regs.set d (s.regs.get r), rip := s.rip + 3#64} :=
  Crypto.Poly1305.X86_64.move_effect s d r live

set_option maxRecDepth 8192 in
theorem emit_effect (s : Cpu) (k : Nat) (live : s.ms = none) :
    let t := execute (emitColumn k) s
    readAccumulator t = nextColumn (readAccumulator s) ∧
    ColumnStoreFrame s t (s.regs.get .rsp + BitVec.ofNat 64 (k * 8)) (readAccumulator s).low := by
  simp only [emitColumn, execute, List.foldl_cons, List.foldl_nil, save_word_effect _ _ _ _ _ live]
  rw [step_move (d := .r8) (r := .r9), step_move (d := .r9) (r := .r10)] <;> try exact live
  obtain ⟨regs, mem, active, _⟩ := step_clear
    {s with
      mem := s.mem.writeSize .q (s.regs.get .rsp + BitVec.ofNat 64 (k * 8)) (s.regs.get .r8)
      regs := (s.regs.set .r8 (s.regs.get .r9)).set .r9 (s.regs.get .r10)
      rip := s.rip + BitVec.ofNat 64 (if k = 0 then 4 else 5) + 3#64 + 3#64} .r10 live
  constructor
  · unfold readAccumulator nextColumn
    simp (config := {decide := true}) [regs, Regs.get_set_same, Regs.get_set_ne]
  · refine ⟨mem, ?_, ?_, ?_, ?_, active⟩ <;>
      simp (config := {decide := true}) [regs, Regs.get_set_ne]

theorem column_effect (s : Cpu) (k : Nat) (pairs : Products) (live : s.ms = none)
    (count : pairs.length ≤ 4) (carry : (readAccumulator s).value < B ^ 2) :
    let total := (readAccumulator s).value + columnValue s pairs
    let t := execute (column k pairs) s
    (readAccumulator t).value = total / B ∧ (readAccumulator t).value < B ^ 2 ∧
      ColumnStoreFrame s t (s.regs.get .rsp + BitVec.ofNat 64 (k * 8)) (BitVec.ofNat 64 total) := by
  have bound := columnValue_le s pairs
  have fit : (readAccumulator s).value + columnValue s pairs < B ^ 3 := by
    simp only [B, Nat.reducePow] at bound carry ⊢
    omega
  let mid := execute (pairs.flatMap (fun (i,j) => multiplyAccumulate i j)) s
  obtain ⟨value, frame⟩ := accumulate_column s pairs live fit
  obtain ⟨emitted, stores⟩ := emit_effect mid k frame.live
  have split := split_column (readAccumulator mid)
  have word := (readAccumulator mid).low.isLt
  let total := (readAccumulator s).value + columnValue s pairs
  have lo : (readAccumulator mid).low = BitVec.ofNat 64 total := by
    apply BitVec.eq_of_toNat_eq
    change (readAccumulator mid).low.toNat = total % B
    rw [show total = (readAccumulator mid).value from value.symm, split]
    simp only [B, Nat.reducePow] at word ⊢
    omega
  have hi : (nextColumn (readAccumulator mid)).value = total / B := by
    rw [show total = (readAccumulator mid).value from value.symm, split]
    simp only [B, Nat.reducePow] at word ⊢
    omega
  rw [column, execute_append]
  refine ⟨?_, ?_, ⟨?_, stores.stack.trans frame.stack, stores.left.trans frame.left,
    stores.right.trans frame.right, stores.target.trans frame.target, stores.live⟩⟩
  · rw [emitted, hi]
  · rw [emitted]
    exact ARM64.nextColumn_lt _
  · rw [stores.memory, frame.memory, frame.stack, lo]

end Crypto.X25519.Mul.Standard.X86_64
