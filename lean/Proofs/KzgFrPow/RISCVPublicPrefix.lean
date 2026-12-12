import Proofs.KzgFrPow.RISCVFinish
import Proofs.KzgFrPow.RISCVPublicCopy

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Kzg.FrInverse.RISCV64 (copy_iterations_reach)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)

def positionEvents (pc : Addr) : List Nat → List (List Access)
  | [] => []
  | size :: tail => [.fetch pc size] :: positionEvents (pc + BitVec.ofNat 64 size) tail

theorem place_only {routine : Routine} {off : Nat} {ops : List Op}
    (cert : checkFragment routine off ops = true)
    (pure : ∀ op ∈ ops, ∀ s : CPU, op.accesses s = [.fetch s.pc op.width])
    (s : CPU) : observations ops s = positionEvents s.pc (ops.map Op.width) := by
  induction ops generalizing off s with
  | nil => rfl
  | cons op tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at cert
    have head := pure op List.mem_cons_self s
    cases tail with
    | nil =>
      change op.accesses s :: [] = _
      rw [head]
      rfl
    | cons next xs =>
      have pc := op.linear_pc (by simpa using cert.1.2) s
      have tail := ih cert.2 (fun k h => pure k (List.mem_cons_of_mem _ h)) (op.step s)
      change op.accesses s :: observations (next :: xs) (op.step s) = _
      rw [head, tail, pc]
      rfl

private theorem base_cursors_trace (s : CPU) :
    observations saveAndCopyCursors s = positionEvents s.pc [2, 2, 2, 4, 2] := by
  apply place_only setup_checked.1
  intro op hit u
  simp only [saveAndCopyCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem one_cursors_trace (s : CPU) :
    observations literalAndCopyCursors s = positionEvents s.pc [4, 4, 4, 2, 2] := by
  apply place_only setup_checked.2.1
  intro op hit u
  simp only [literalAndCopyCursors, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem out_cursors_trace (s : CPU) : observations outputSetup s = positionEvents s.pc [2, 2, 2] := by
  apply place_only output_setup_checked
  intro op hit u
  simp only [outputSetup, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl <;> rfl

structure PublicCall {base : Addr} (a b : Invocation base) : Prop where
  stack : a.cpu.reg 2#5 = b.cpu.reg 2#5
  source : a.cpu.reg 10#5 = b.cpu.reg 10#5
  exponent : a.cpu.reg 11#5 = b.cpu.reg 11#5
  destination : a.cpu.reg 12#5 = b.cpu.reg 12#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5
  value : exponentAt a.cpu = exponentAt b.cpu

private theorem frame_public_at (n : Nat) (slots : List (Crypto.RISCV64.Reg × Nat))
    {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5) :
    observations (saveRegisters n slots) s = observations (saveRegisters n slots) t := by
  induction slots generalizing s t with
  | nil => rfl
  | cons slot slots ih =>
    rcases slot with ⟨r, i⟩
    change observations (scalar (.store .double r 2 (BitVec.ofNat 64 (n + 8 * i))) 2 :: _) s = _
    simp only [observations]
    congr 1
    · change [Access.fetch s.pc 2, Access.write (s.reg 2#5 + _) .double] = _
      rw [pc, sp]
      rfl
    · apply ih
      · change s.pc + 2#64 = t.pc + 2#64
        rw [pc]
      · exact sp

theorem entry_events_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    entryEvents a.cpu = entryEvents b.cpu := by
  have pc := a.pc.trans b.pc.symm
  unfold entryEvents frame
  simp only [observations]
  congr 1
  · change [Access.fetch a.cpu.pc 2] = [Access.fetch b.cpu.pc 2]
    rw [pc]
  · apply frame_public_at
    · rw [reserved_effect, reserved_effect]
      change a.cpu.pc + 2#64 = b.cpu.pc + 2#64
      rw [pc]
    · rw [reserved_effect, reserved_effect]
      change (a.cpu.put 2#5 (stackBase 96 a.cpu)).reg 2#5 = (b.cpu.put 2#5 (stackBase 96 b.cpu)).reg 2#5
      simp only [Crypto.RISCV64.reg_put, if_pos rfl, if_neg (by decide : (2#5 : Crypto.RISCV64.Reg) ≠ 0), stackBase, same.stack]

theorem setup_events_public {base : Addr} {s t : CPU}
    (pcS : s.pc = base + 0x1c#64) (pcT : t.pc = base + 0x1c#64)
    (stack : s.reg 2#5 = t.reg 2#5) (source : s.reg 10#5 = t.reg 10#5) :
    setupEvents s = setupEvents t := by
  obtain ⟨pc1, _, _, _, src1, dst1, count1, _⟩ := input_copy_cursors s
  obtain ⟨pc2, _, _, _, src2, dst2, count2, _⟩ := input_copy_cursors t
  have entry : s.pc = t.pc := pcS.trans pcT.symm
  have first : PublicCopy (firstCursors s) (firstCursors t) :=
    ⟨pc1.trans ((congrArg (· + 12#64) entry).trans pc2.symm),
      src1.trans (source.trans src2.symm), dst1.trans ((congrArg (· + 32#64) stack).trans dst2.symm), count1.trans count2.symm⟩
  obtain ⟨atOneS, stackS, _, _⟩ := first_copy_end s
  obtain ⟨atOneT, stackT, _, _⟩ := first_copy_end t
  have nextS : (baseCopied s).pc = base + 0x3a#64 := by rw [atOneS, pcS, BitVec.add_assoc]; rfl
  have nextT : (baseCopied t).pc = base + 0x3a#64 := by rw [atOneT, pcT, BitVec.add_assoc]; rfl
  obtain ⟨oneS, _, _, _, literalS, accS, finalS, _⟩ := literal_copy_cursors (baseCopied s) nextS
  obtain ⟨oneT, _, _, _, literalT, accT, finalT, _⟩ := literal_copy_cursors (baseCopied t) nextT
  have second : PublicCopy (oneCursors s) (oneCursors t) :=
    ⟨oneS.trans oneT.symm, literalS.trans literalT.symm,
      accS.trans (stackS.trans (stack.trans (stackT.symm.trans accT.symm))), finalS.trans finalT.symm⟩
  have endS := (copy_iterations_reach (n := 4) (oneCursors s) (by decide) (by decide) finalS).1
  have endT := (copy_iterations_reach (n := 4) (oneCursors t) (by decide) (by decide) finalT).1
  have endPC : (oneCopied s).pc = (oneCopied t).pc := endS.trans ((congrArg (· + 18#64) second.pc).trans endT.symm)
  have last : observations [initialBit] (oneCopied s) = observations [initialBit] (oneCopied t) := by
    change [[Access.fetch (oneCopied s).pc 4]] = [[Access.fetch (oneCopied t).pc 4]]
    rw [endPC]
  unfold setupEvents
  rw [base_cursors_trace, base_cursors_trace, entry, copy_events_public 4 first,
    one_cursors_trace, one_cursors_trace, nextS, nextT, copy_events_public 4 second, last]

theorem setup_prefix_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    enterScanEvents a.cpu = enterScanEvents b.cpu :=
  congrArg₂ List.append (entry_events_public same)
    (setup_events_public (power_frame_pc a.pc) (power_frame_pc b.pc)
      ((power_frame_sp a.cpu).trans ((congrArg (· - 208#64) same.stack).trans (power_frame_sp b.cpu).symm))
      ((power_frame_reg a.cpu 10#5 (by decide)).trans (same.source.trans (power_frame_reg b.cpu 10#5 (by decide)).symm)))

end Crypto.Kzg.FrPow.RISCV64
