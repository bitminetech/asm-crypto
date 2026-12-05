import Proofs.KzgFrInverse.RISCVFinish
import Proofs.KzgFrInverse.RISCVPublicCopy

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op observations)

def positionEvents (pc : Addr) : List Nat → List (List Access)
  | [] => []
  | size :: tail => [.fetch pc size] :: positionEvents (pc + BitVec.ofNat 64 size) tail

private theorem place_only {routine : Routine} {off : Nat} {ops : List Op}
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

private theorem inverse_call_trace (s : CPU) :
    observations inverseCallCode s = positionEvents s.pc [4, 4, 4] := by
  apply place_only inverse_call_checked
  intro op hit u
  simp only [inverseCallCode, placeExponent, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with rfl | rfl | rfl <;> rfl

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
  destination : a.cpu.reg 10#5 = b.cpu.reg 10#5
  source : a.cpu.reg 11#5 = b.cpu.reg 11#5
  link : a.cpu.reg 1#5 = b.cpu.reg 1#5

theorem entry_events_public {base : Addr} {a b : Invocation base} (same : PublicCall a b) :
    entryEvents a.cpu = entryEvents b.cpu := by
  have pc := a.pc.trans b.pc.symm
  have lookup : (prepared a.cpu).pc = (prepared b.cpu).pc := by
    unfold prepared
    rw [(entered_frame_matches a.cpu).1, (entered_frame_matches b.cpu).1,
      Crypto.HMACSHA256.RISCV64.enteredFrame_pc, Crypto.HMACSHA256.RISCV64.enteredFrame_pc, pc]
  have sp : (enteredPower a.cpu).reg 2#5 = (enteredPower b.cpu).reg 2#5 :=
    (entered_power_effect a.pc).sp.trans ((congrArg (· - 112#64) same.stack).trans (entered_power_effect b.pc).sp.symm)
  unfold entryEvents inverseEnterEvents
  rw [(entered_frame_observations a.cpu).1, (entered_frame_observations b.cpu).1, pc, same.stack,
    inverse_call_trace, inverse_call_trace, lookup,
    (entered_frame_observations (enteredPower a.cpu)).2, (entered_frame_observations (enteredPower b.cpu)).2,
    (entered_power_effect a.pc).pc, (entered_power_effect b.pc).pc, sp]

theorem setup_events_public {base : Addr} {s t : CPU}
    (pcS : s.pc = base + 0x1c#64) (pcT : t.pc = base + 0x1c#64)
    (stack : s.reg 2#5 = t.reg 2#5) (source : s.reg 11#5 = t.reg 11#5) :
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
      ((power_frame_sp a.pc).trans ((congrArg (· - 288#64) same.stack).trans (power_frame_sp b.pc).symm))
      ((power_frame_register a.pc).2.1.trans (same.source.trans (power_frame_register b.pc).2.1.symm)))

end Crypto.Kzg.FrInverse.RISCV64
