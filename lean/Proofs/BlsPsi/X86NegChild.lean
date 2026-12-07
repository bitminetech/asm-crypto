import Proofs.BlsPsi.X86Invocation

namespace Crypto.BlsPsi.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (clobbers body body_context keeps_unclobbered body_serial program_end memoryWords
  resultAddr inputAddr stackAddr input answer writeWords Grants SameAddress)

namespace Neg
export Crypto.BlsFpNeg.X86_64 (Replay program path public_trace)
end Neg

private theorem body_frame (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))


structure NegCall (base : Val) (a : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  code : loaded BlsFpNeg.x86Instructions base s
  grants : Grants base a s
  wx : ∀ p, a.executable p → ¬a.writable p
  constants : memoryWords s (base+BitVec.ofNat 64 BlsFpNeg.x86ModulusOffset) = modulusWords
  valid : (memoryWords s (inputAddr s)).value < modulus
  returnCanonical : canonical (s.mem.readSize .q (stackAddr s)) = true
  linkOutside : ∀ i : Fin 8, 48 ≤ (stackAddr s+BitVec.ofNat 64 i.val-resultAddr s).toNat

def negated (s : Cpu) := execute Neg.program s

structure NegEffect (s t : Cpu) : Prop where
  mem : byteView t.mem = writeWords (byteView s.mem) (resultAddr s) (answer s)
  pc : t.rip = s.mem.readSize .q (stackAddr s)
  stack : t.regs.get .rsp = stackAddr s+8#64
  live : t.ms = none
  regs : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : BlsFpNeg.Result (input s).bytes (answer s).bytes

set_option maxRecDepth 16000 in
theorem neg_effect {base : Val} {a : Authority} {s : Cpu} (c : NegCall base a s) : NegEffect s (negated s) := by
  let before := execute body s
  have kept (r : GPR) (h : r ∉ clobbers) : before.regs.get r = s.regs.get r :=
    body_frame body s c.live (fun _ h => h) r h
  have constants : memoryWords s (s.rip+BitVec.ofNat 64 BlsFpNeg.x86ModulusOffset) = modulusWords := by
    rw [c.pc]; exact c.constants
  obtain ⟨memory,running,reference⟩ := body_serial s c.live constants c.valid
  change byteView before.mem = writeWords (byteView s.mem) (resultAddr s) (answer s) at memory
  have sp : before.regs.get .rsp = stackAddr s := kept _ (by decide)
  have pureReturn : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (stackAddr s) := by
    rw [sp,byteView_read64,byteView_read64,memory,writeWords]
    exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _ (c.linkOutside j))
  have ready : before.stopped = false := by simp [Cpu.stopped,show before.ms = none from running]
  unfold negated
  rw [program_end s,return_effect before ready (by rw [pureReturn]; exact c.returnCanonical)]
  have register (r : GPR) (preserved : r ∉ clobbers) (apart : r ≠ .rsp) :
      (((before.regs).set .rsp (before.regs.get .rsp+8#64)).get r) = s.regs.get r := by
    rw [Regs.get_set_ne _ _ _ _ apart.symm]
    exact kept r preserved
  refine ⟨memory,pureReturn,?_,running,?_,reference⟩
  · rw [Regs.get_set_same,sp]
  · intro i
    fin_cases i <;> exact register _ (by decide) (by decide)

theorem negate_pair {base : Val} {a b : Authority} {s t : Cpu}
    (left : NegCall base a s) (right : NegCall base b t) (same : SameAddress s t) :
    ∃ events, Neg.Replay BlsFpNeg.x86Instructions base a s Neg.program events (negated s) ∧
      Neg.Replay BlsFpNeg.x86Instructions base b t Neg.program events (negated t) ∧
      NegEffect s (negated s) ∧ NegEffect t (negated t) := by
  obtain ⟨trace,l⟩ := Neg.path left.pc left.code left.live left.grants left.wx
  obtain ⟨other,r⟩ := Neg.path right.pc right.code right.live right.grants right.wx
  rw [← Neg.public_trace l r same left.pc] at r
  exact ⟨trace,l,r,neg_effect left,neg_effect right⟩

end Crypto.BlsPsi.X86_64
