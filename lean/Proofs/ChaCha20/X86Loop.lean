import Proofs.ChaCha20.X86Round
import Proofs.ChaCha20.Stream
import Mathlib.Tactic.IntervalCases

namespace Crypto.ChaCha20.X86_64

open X86

def decrement : Instr := ⟨.un .dec .d (.reg .rax), 2⟩
def branchBack : Instr := ⟨.jcc .ne (-246#64), 6⟩
def controlCode : List Instr := [decrement, branchBack]

set_option maxRecDepth 16384 in
theorem control_decoded :
    (blockCode.map fun code => (code.filter fun (off, _) => loopControl ≤ off && off < 0x12b).map Prod.snd) =
      some controlCode := by decide +kernel

private theorem countdown_values : ∀ i : Fin 10,
    Value.trunc .d (BitVec.ofNat 64 (i.val + 1)) = BitVec.ofNat 64 (i.val + 1) ∧
    Value.writeView .d 0#64 (Flags.subResult .d (BitVec.ofNat 64 (i.val + 1)) 1#64) = BitVec.ofNat 64 i.val ∧
    Value.isZero .d (Flags.subResult .d (BitVec.ofNat 64 (i.val + 1)) 1#64) = (i.val == 0) := by
  decide +kernel

private theorem decrement_effect (cpu : Cpu) (n : Nat) (fits : n < 10)
    (live : cpu.stopped = false) (counter : cpu.regs.get .rax = BitVec.ofNat 64 (n + 1)) :
    let out := step decrement cpu
    out = {cpu with
      rip := cpu.rip + 2#64
      regs := cpu.regs.set .rax (BitVec.ofNat 64 n)
      flags := Flags.dec .d (BitVec.ofNat 64 (n + 1)) cpu.flags} ∧
    out.flags.zf = (n == 0) := by
  have values := countdown_values ⟨n, fits⟩
  have size : Value.trunc .d (BitVec.ofNat 64 (n + 1)) = BitVec.ofNat 64 (n + 1) := values.1
  have result : ∀ old : Val,
    Value.writeView .d old (Flags.subResult .d (BitVec.ofNat 64 (n + 1)) 1#64) =
      BitVec.ofNat 64 n := fun _ => values.2.1
  have stepEq : step decrement cpu = {cpu with
      rip := cpu.rip + 2#64
      regs := cpu.regs.set .rax (BitVec.ofNat 64 n)
      flags := Flags.dec .d (BitVec.ofNat 64 (n + 1)) cpu.flags} := by
    simp [decrement, step, live, Cpu.readOperand, Cpu.writeOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, counter, size, result]
  rw [stepEq]
  exact ⟨rfl, values.2.2⟩

theorem control_effect (cpu : Cpu) (n : Nat) (fits : n < 10)
    (live : cpu.stopped = false) (counter : cpu.regs.get .rax = BitVec.ofNat 64 (n + 1))
    (back : canonical (cpu.rip - 238#64) = true) :
    let out := execute controlCode cpu
    out = {cpu with
      rip := cpu.rip + (if n = 0 then 8#64 else -238#64)
      regs := cpu.regs.set .rax (BitVec.ofNat 64 n)
      flags := Flags.dec .d (BitVec.ofNat 64 (n + 1)) cpu.flags} := by
  let mid := step decrement cpu
  have decr := decrement_effect cpu n fits live counter
  change mid = _ ∧ mid.flags.zf = _ at decr
  have ready : mid.stopped = false := by rw [decr.1]; exact live
  have atNext : mid.rip = cpu.rip + 2#64 := by rw [decr.1]
  have target : mid.rip + 6#64 + -246#64 = cpu.rip - 238#64 := by
    rw [atNext, BitVec.sub_eq_add_neg]
    simp [BitVec.add_assoc]
  change step branchBack mid = _
  simp only [branchBack, step, ready, Bool.false_eq_true, if_false]
  change (if Cc.ne.eval mid.flags then mid.setRipChecked (mid.rip + 6#64 + -246#64)
    else mid.setRip (mid.rip + 6#64)) = _
  rw [target]
  have taken : Cc.ne.eval mid.flags = Bool.not (n == 0) := by
    change Bool.not mid.flags.zf = _
    rw [decr.2]
  rw [taken]
  by_cases empty : n = 0
  · have zero : (n == 0) = true := by simp [empty]
    rw [zero]
    change mid.setRip (mid.rip + 6#64) = _
    rw [atNext, decr.1, if_pos empty]
    simp [Cpu.setRip, BitVec.add_assoc]
  · have positive : (n == 0) = false := by simp [empty]
    rw [positive]
    change mid.setRipChecked (cpu.rip - 238#64) = _
    rw [if_neg empty]
    simp only [Cpu.setRipChecked, back, Bool.true_eq_false, if_false, if_true]
    rw [decr.1]
    simp [Cpu.setRip, BitVec.sub_eq_add_neg]


def runRound (cpu : Cpu) : Cpu := execute (doubleOps.flatMap VecOp.instructions) cpu

def turn (cpu : Cpu) : Cpu := execute controlCode (runRound cpu)

def runLoop : Nat → Cpu → Cpu
  | 0, cpu => cpu
  | n + 1, cpu => runLoop n (turn cpu)

private theorem round_state (cpu : Cpu) (h : cpu.stopped = false) :
    readWords (runRound cpu).xmm = EthLib.Cryptography.ChaCha20Poly1305.doubleRound (readWords cpu.xmm) := by
  have effect := round_computes cpu h
  rw [round_decoded, Option.map_some, Option.some.injEq] at effect
  exact effect

attribute [local irreducible] runRound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem loop_effect (n : Nat) (bounded : n ≤ 10) (cpu : Cpu)
    (live : cpu.stopped = false) (timer : cpu.regs.get .rax = BitVec.ofNat 64 n)
    (address : canonical cpu.rip = true) :
    let out := runLoop n cpu
    readWords out.xmm = rounds n (readWords cpu.xmm) ∧
    out.rip = cpu.rip + (if n = 0 then 0#64 else 246#64) ∧
    out.regs.get .rax = 0#64 ∧ out.mem = cpu.mem ∧ out.stopped = false ∧
    (∀ r : GPR, r ≠ .rax → out.regs.get r = cpu.regs.get r) := by
  induction n generalizing cpu with
  | zero => simp [runLoop, rounds, live, timer]
  | succ n ih =>
    let body := runRound cpu
    let next := turn cpu
    have geometry : vectorStable body = vectorStable cpu ∧
        body.rip = cpu.rip + 238#64 ∧ body.stopped = false := by
      simpa only [body, runRound] using round_frame cpu live
    have registers : body.regs = cpu.regs := by
      exact (show (vectorStable body).regs = (vectorStable cpu).regs from congrArg Cpu.regs geometry.1)
    have mem : body.mem = cpu.mem := by
      exact (show (vectorStable body).mem = (vectorStable cpu).mem from congrArg Cpu.mem geometry.1)
    have backward : body.rip - 238#64 = cpu.rip := by rw [geometry.2.1, BitVec.add_sub_cancel]
    have tick := control_effect body n (by omega) geometry.2.2
      (by rw [registers, timer]) (by rw [backward]; exact address)
    change next = _ at tick
    have pcmove : next.rip = cpu.rip + (if n = 0 then 246#64 else 0#64) := by
      rw [tick]
      change body.rip + _ = _
      rw [geometry.2.1]
      by_cases empty : n = 0 <;> simp [empty, BitVec.add_assoc]
    have regsNext : next.regs = cpu.regs.set .rax (BitVec.ofNat 64 n) := by
      rw [tick]
      exact congrArg (fun regs => regs.set .rax (BitVec.ofNat 64 n)) registers
    have nextLive : next.stopped = false := by rw [tick]; exact geometry.2.2
    have nextMem : next.mem = cpu.mem := by rw [tick]; exact mem
    have nextWords : readWords next.xmm = EthLib.Cryptography.ChaCha20Poly1305.doubleRound (readWords cpu.xmm) := by
      rw [tick]
      exact round_state cpu live
    by_cases done : n = 0
    · subst n
      change readWords next.xmm = _ ∧ _
      refine ⟨nextWords, by first | simpa using pcmove | (simp at pcmove; exact pcmove), ?_, nextMem, nextLive, ?_⟩
      · change next.regs.get .rax = 0#64
        rw [regsNext, Regs.get_set_same]
      · intro r hr
        change next.regs.get r = cpu.regs.get r
        rw [regsNext, Regs.get_set_ne _ _ _ _ (Ne.symm hr)]
    · have again : next.rip = cpu.rip := by simpa [done] using pcmove
      have tail := ih (by omega) next nextLive (by rw [regsNext, Regs.get_set_same])
        (by rw [again]; exact address)
      refine ⟨?_, ?_, tail.2.2.1, tail.2.2.2.1.trans nextMem, tail.2.2.2.2.1, ?_⟩
      · change readWords (runLoop n next).xmm = _
        rw [tail.1, nextWords, rounds]
      · change (runLoop n next).rip = _
        rw [tail.2.1, again]
        simp [done]
      · intro r other
        change (runLoop n next).regs.get r = _
        rw [tail.2.2.2.2.2 r other, regsNext, Regs.get_set_ne _ _ _ _ (Ne.symm other)]

end Crypto.ChaCha20.X86_64
