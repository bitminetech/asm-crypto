import Proofs.AES128GHASH.X86.PublicCycle

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copyByte_step copyByte_empty)

private theorem run_latch_append (ops tail : List Instr) (s : Cpu) :
    execute (ops ++ tail) s = execute tail (execute ops s) := by
  simp only [execute, List.foldl_append]

theorem multiply_code_run (s : Cpu) (n : Nat) : execute (multiplicationCode n) s = multiply s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [multiplicationCode, run_latch_append, ih, multiply, cycleCode, run_body_encodings, cycle]

set_option maxRecDepth 8192 in
theorem multiply_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {left right : List Event} (pc : s.rip = t.rip) (canonicalPC : canonical s.rip = true)
    (liveS : s.ms = none) (liveT : t.ms = none) (leftCount : s.regs.get .rbx = 128#64)
    (rightCount : t.regs.get .rbx = 128#64)
    (zeroS : (values s.regs).sum = ⟨0, 0⟩) (zeroT : (values t.regs).sum = ⟨0, 0⟩)
    (n : Nat) (fits : n ≤ 128)
    (pathS : Replay base a s (multiplicationCode n) left outS)
    (pathT : Replay base b t (multiplicationCode n) right outT) : left = right := by
  induction n generalizing left right outS outT with
  | zero => cases pathS; cases pathT; rfl
  | succ n ih =>
    obtain ⟨firstS, lastS, setsS, beforeS, nextS⟩ := pathS.split (front := multiplicationCode n) (back := cycleCode)
    obtain ⟨firstT, lastT, setsT, beforeT, nextT⟩ := pathT.split (front := multiplicationCode n) (back := cycleCode)
    have smaller : n ≤ 128 := by omega
    have sameBefore := ih smaller beforeS beforeT
    have canonT : canonical t.rip = true := by rwa [← pc]
    have leftPC := (multiply_effect s liveS canonicalPC leftCount zeroS n smaller).2.2.2.1
    have rightPC := (multiply_effect t liveT canonT rightCount zeroT n smaller).2.2.2.1
    rw [multiply_code_run] at nextS nextT
    have nextPC : (multiply s n).rip = (multiply t n).rip := by rw [leftPC, rightPC, pc]
    have sameNext := cycle_public nextPC nextS nextT
    rw [setsS, setsT, sameBefore, sameNext]

#print axioms multiply_public
end AES128GHASH.X86_64
