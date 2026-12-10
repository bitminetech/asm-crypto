import Proofs.BlsFpSqrt.X86StandardPublicSquare
namespace Crypto.BlsFpSqrt.X86_64.Standard
open Crypto.BlsFpSqrt.X86_64 (compareWord compare_word xorRight accumulateWord repetitions scan compareTest reject compare_start compareStart compareSetup copySetup finish reported setStatus report copied copy_result)
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (operationChecked operation_checked execute_append loadWord load_word_effect
  leaWord lea_word_effect localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append observe_pair pure_observe)
open Crypto.X86_64 (linear)

private def Cursors (s t : Cpu) : Prop :=
  s.regs.get .rcx = t.regs.get .rcx ∧ s.regs.get .rdx = t.regs.get .rdx

private theorem compare_word_public {s t : Cpu} (pc : s.rip = t.rip) (same : Cursors s t)
    (left : s.ms = none) (right : t.ms = none) : publicEvents compareWord s = publicEvents compareWord t := by
  apply observe_pair Cursors same pc ((compare_word s left).live.trans left) ((compare_word t right).live.trans right)
  · intro i found
    have checked : compareWord.all (fun i => operationChecked i.op && linear i) = true := by decide +kernel
    have yes := List.all_eq_true.mp checked i found
    simp only [Bool.and_eq_true] at yes
    exact ⟨operation_checked yes.1, yes.2⟩
  · intro i found a b liveA liveB ptr
    obtain ⟨hl, hr⟩ := ptr
    simp only [compareWord, List.mem_cons, List.not_mem_nil, or_false] at found
    rcases found with rfl | rfl | rfl | rfl | rfl
    · constructor
      · simp [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, hl]
      · rw [load_word_effect _ _ _ _ _ liveA, load_word_effect _ _ _ _ _ liveB]
        exact ⟨by simpa using hl, by simpa using hr⟩
    · constructor
      · simp [xorRight, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg, hr]
      · simpa (config := {decide := true}) [Cursors, xorRight, step, Cpu.stopped, liveA, liveB, Op.lockIllegal,
          wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.getReg,
          Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get_set_ne] using And.intro hl hr
    · refine ⟨rfl, ?_⟩
      simpa (config := {decide := true}) [Cursors, accumulateWord, step, Cpu.stopped, liveA, liveB, Op.lockIllegal,
        wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
        Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get_set_ne] using And.intro hl hr
    · refine ⟨rfl, ?_⟩
      rw [lea_word_effect _ _ _ _ _ liveA, lea_word_effect _ _ _ _ _ liveB]
      simp (config := {decide := true}) [Cursors, Regs.get_set_same, Regs.get_set_ne, Value.writeView_q, hl, hr]
    · refine ⟨rfl, ?_⟩
      rw [lea_word_effect _ _ _ _ _ liveA, lea_word_effect _ _ _ _ _ liveB]
      simp (config := {decide := true}) [Cursors, Regs.get_set_same, Regs.get_set_ne, Value.writeView_q, hl, hr]

private theorem scan_public (n : Nat) {s t : Cpu} (pc : s.rip = t.rip) (same : Cursors s t)
    (left : s.ms = none) (right : t.ms = none) :
    publicEvents (repetitions n) s = publicEvents (repetitions n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [repetitions, publicEvents_append, publicEvents_append, ih]
    have a := scan n s left
    have b := scan n t right
    have cur : Cursors (execute (repetitions n) s) (execute (repetitions n) t) := by
      unfold Cursors
      rw [a.left, b.left, a.right, b.right, same.1, same.2]
      exact ⟨rfl, rfl⟩
    rw [compare_word_public (by rw [a.pc, b.pc, pc]) cur (a.live.trans left) (b.live.trans right)]

private theorem tests_public {s t : Cpu} (pc : s.rip = t.rip)
    (left : s.ms = none) (right : t.ms = none) :
    publicEvents [compareTest, reject] s = publicEvents [compareTest, reject] t := by
  have next (u : Cpu) (live : u.ms = none) : (step compareTest u).rip = u.rip + 3#64 := by
    simp [compareTest, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.getReg, Cpu.setRip]
  change [(s.rip, compareTest, []), ((step compareTest s).rip, reject, [])] =
    [(t.rip, compareTest, []), ((step compareTest t).rip, reject, [])]
  rw [next s left, next t right, pc]

theorem decision_public {fast : Bool} {base : Val} {c d : Invocation fast base} {x y : Cpu}
    (same : SamePublic c d) (left : Squared c x) (right : Squared d y) :
    publicEvents decisionProgram x = publicEvents decisionProgram y := by
  have a := compare_start x left.live
  have b := compare_start y right.live
  have pc : (compareStart x).rip = (compareStart y).rip := by rw [a.pc, b.pc, left.pc, right.pc]
  have cur : Cursors (compareStart x) (compareStart y) := by
    unfold Cursors
    rw [a.left, b.left, left.stack, right.stack, same.stack, a.right, b.right,
      left.savedInput, right.savedInput, same.input]
    exact ⟨rfl, rfl⟩
  have first : publicEvents compareSetup x = publicEvents compareSetup y := by
    apply pure_observe _ _ (left.pc.trans right.pc.symm) a.live b.live
    · intro i inside u
      simp only [compareSetup, List.mem_cons, List.not_mem_nil, or_false] at inside
      rcases inside with rfl | rfl | rfl <;> rfl
    · decide +kernel
  unfold decisionProgram
  rw [publicEvents_append compareSetup _ x, publicEvents_append compareSetup _ y, first]
  change (_ ++ publicEvents (repetitions 6 ++ [compareTest, reject]) (compareStart x)) =
    (_ ++ publicEvents (repetitions 6 ++ [compareTest, reject]) (compareStart y))
  rw [publicEvents_append (repetitions 6) _ (compareStart x),
    publicEvents_append (repetitions 6) _ (compareStart y), scan_public 6 pc cur a.live b.live]
  have afterX := scan 6 (compareStart x) a.live
  have afterY := scan 6 (compareStart y) b.live
  rw [tests_public (by rw [afterX.pc, afterY.pc, pc]) (afterX.live.trans a.live) (afterY.live.trans b.live)]

end Crypto.BlsFpSqrt.X86_64.Standard
