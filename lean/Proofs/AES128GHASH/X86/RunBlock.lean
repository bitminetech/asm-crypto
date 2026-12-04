import Proofs.AES128GHASH.X86.BlockEffect

namespace AES128GHASH.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (move move_effect)

def runBlock (s : Cpu) : Cpu :=
  execute commitBlock (multiply (execute prepareBlock s) 128)

private theorem commit_effect (s : Cpu) (live : s.ms = none) (home : canonical (s.rip - 162#64) = true) :
    let out := execute commitBlock s
    (values out.regs).input = (values s.regs).sum ∧ out.rip = s.rip - 162#64 ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.flags.df = s.flags.df ∧
      ∀ r, r ≠ .r8 → r ≠ .r9 → out.regs.get r = s.regs.get r := by
  simp only [commitBlock, execute, List.foldl_cons, List.foldl_nil]
  rw [move_effect _ .r8 .r12 live, move_effect _ .r9 .r13 (by exact live)]
  have back : s.rip + 3#64 + 3#64 + 5#64 + (-173#64) = s.rip - 162#64 := by
    simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have canonicalBack : canonical (s.rip + 3#64 + 3#64 + 5#64 + (-173#64)) = true := by
    rwa [back]
  rw [step_jmp_rel _ (by exact live) (by exact canonicalBack)]
  refine ⟨?_, back, rfl, live, rfl, ?_⟩
  · simp (config := {decide := true}) only [values, Regs.get_set_same, Regs.get_set_ne]
  · intro r noHi noLo
    rw [Regs.get_set_ne _ _ _ _ noLo.symm, Regs.get_set_ne _ _ _ _ noHi.symm]

theorem multiply_direction (s : Cpu) (live : s.ms = none) (pc : canonical s.rip = true)
    (rounds : s.regs.get .rbx = 128#64) (blank : (values s.regs).sum = ⟨0, 0⟩)
    (n : Nat) (fits : n ≤ 128) : (multiply s n).flags.df = s.flags.df := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let prior := multiply s n
    let body := run bodyInstructions prior
    have progress := multiply_effect s live pc rounds blank n (by omega)
    have samePC : prior.rip = s.rip := by
      simpa [show n ≠ 128 by omega] using progress.2.2.2.1
    have bodyResult := body_effect prior progress.2.2.1
    have target : canonical (body.rip - 66#64) = true := by
      rw [show body.rip = _ from bodyResult.2.2.2, BitVec.add_sub_cancel, samePC]
      exact pc
    change (execute latch body).flags.df = _
    exact (latch_direction body bodyResult.2.2.1 target).trans (
      (body_keeps_direction bodyInstructions prior progress.2.2.1).trans (ih (by omega)))

structure BlockEffect (s t : Cpu) : Prop where
  hash : (values t.regs).input.pack =
    mul ((values s.regs).input.pack ^^^ (sourcePair s).pack)
      (Limbs.mk (s.regs.get .r10) (s.regs.get .r11)).pack
  cursor : t.regs.get .rdx = s.regs.get .rdx + 16#64
  left : t.regs.get .rcx = s.regs.get .rcx - 16#64
  pc : t.rip = s.rip - 48#64
  memory : t.mem = s.mem
  active : t.ms = none
  direction : t.flags.df = s.flags.df
  regs : ∀ r ∈ loopRegs, t.regs.get r = s.regs.get r

attribute [local irreducible] execute multiply

private theorem finish_block (s start product : Cpu) (ready : Prepared s start)
    (productPC : product.rip = start.rip + 70#64)
    (productLive : product.ms = none) (productMemory : product.mem = start.mem)
    (productDirection : product.flags.df = start.flags.df)
    (productValue : (values product.regs).sum.pack =
      mul (values start.regs).input.pack (values start.regs).factor.pack)
    (productRegisters : ∀ r ∈ .rdx :: .rcx :: loopRegs, product.regs.get r = start.regs.get r)
    (returnPC : canonical (s.rip - 48#64) = true) :
    BlockEffect s (execute commitBlock product) := by
  let result := execute commitBlock product
  have addr : product.rip - 162#64 = s.rip - 48#64 := by
    rw [productPC, ready.pc]
    simp only [BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  obtain ⟨output, back, mem, running, direction, untouched⟩ :=
    commit_effect product productLive (by rwa [addr])
  have kept (r : GPR) (known : r ∈ .rdx :: .rcx :: loopRegs) (hi : r ≠ .r8) (lo : r ≠ .r9) :
      result.regs.get r = start.regs.get r :=
    (untouched r hi lo).trans (productRegisters r known)
  refine ⟨?_, (kept .rdx (by simp [loopRegs]) (by decide) (by decide)).trans ready.source,
    (kept .rcx (by simp [loopRegs]) (by decide) (by decide)).trans ready.remaining,
    back.trans addr, mem.trans (productMemory.trans ready.memory), running,
    direction.trans (productDirection.trans ready.direction), ?_⟩
  · change (values result.regs).input.pack = _
    rw [show (values result.regs).input = _ from output, productValue, ready.values]
    simp only
    exact congrArg (fun x => mul x (Limbs.mk (s.regs.get .r10) (s.regs.get .r11)).pack) BitVec.xor_append.symm
  · intro r localReg
    have notIn (other : GPR) (excluded : ¬ other ∈ loopRegs) : r ≠ other := fun eq => excluded (eq ▸ localReg)
    exact (kept r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ localReg))
      (notIn .r8 (by simp [loopRegs])) (notIn .r9 (by simp [loopRegs]))).trans (ready.regs r localReg)

private theorem run_block_effect_at (s : Cpu) (n : Nat) (rounds : n = 128)
    (live : s.ms = none) (innerPC : canonical (s.rip + 44#64) = true)
    (returnPC : canonical (s.rip - 48#64) = true) :
    BlockEffect s (execute commitBlock (multiply (execute prepareBlock s) n)) := by
  let start := execute prepareBlock s
  let product := multiply start n
  have fitting : n ≤ 128 := rounds.le
  have ready : Prepared s start := prepare_effect s live
  have startPC : canonical start.rip = true := ready.pc.symm ▸ innerPC
  have zero : (values start.regs).sum = ⟨0, 0⟩ := congrArg LimbsState.sum ready.values
  have progress := multiply_effect start ready.active startPC ready.rounds zero n fitting
  have moved : product.rip = start.rip + 70#64 :=
    progress.2.2.2.1.trans (if_pos rounds)
  have value : (values product.regs).sum.pack =
      mul (values start.regs).input.pack (values start.regs).factor.pack := by
    have through := congrArg (fun value : LimbsState => value.sum.pack) progress.1
    refine through.trans ?_
    change (AES128GHASH.run (values start.regs).input (values start.regs).factor n).sum.pack = _
    rw [rounds]
    exact full_product _ _
  exact finish_block s start product ready moved progress.2.2.1 progress.2.1
    (multiply_direction start ready.active startPC ready.rounds zero n fitting)
    value (multiply_keeps start ready.active startPC ready.rounds zero n fitting) returnPC

theorem run_block_effect (s : Cpu) (live : s.ms = none) (innerPC : canonical (s.rip + 44#64) = true)
    (returnPC : canonical (s.rip - 48#64) = true) : BlockEffect s (runBlock s) :=
  run_block_effect_at s 128 rfl live innerPC returnPC

#print axioms run_block_effect
end AES128GHASH.X86_64
