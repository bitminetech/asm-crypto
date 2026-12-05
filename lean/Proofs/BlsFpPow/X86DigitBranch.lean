import Proofs.BlsFpPow.X86Control

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.FieldReplay (decodeAt)

inductive DigitSite where
  | scan | round

def DigitSite.offset : DigitSite → Nat
  | .scan => 224
  | .round => 494

def DigitSite.condition : DigitSite → Cc
  | .scan => .ne
  | .round => .e

def DigitSite.displacement : DigitSite → Val
  | .scan => 68#64
  | .round => 22#64

def DigitSite.branch (site : DigitSite) : Instr := ⟨.jcc site.condition site.displacement, 2⟩

def DigitSite.taken (site : DigitSite) (d : Nat) : Bool :=
  match site with
  | .scan => d != 0
  | .round => d == 0

theorem DigitSite.fetched (site : DigitSite) :
    decodeAt decodeChunk x86Instructions (site.offset + 25) = some site.branch := by
  cases site <;> decide +kernel

private theorem digit_zero (e n : Nat) : (BitVec.ofNat 64 (digit e n) == 0#64) = (digit e n == 0) := by
  have fits : digit e n < 2 ^ 64 := (digit_bound e n).trans (by decide)
  by_cases zero : digit e n = 0
  · simp [zero]
  · have neq : BitVec.ofNat 64 (digit e n) ≠ 0#64 := by
      intro h
      apply zero
      have natural := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at natural
      exact natural
    simp [zero, neq]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 5000000 in
theorem examine_branch (site : DigitSite) (s : Cpu) (e : Nat) (i : Fin 96) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (literal : s.mem.readSize .q (tableAddress s i.val) = exponentWord e (i.val / 16))
    (target : canonical (s.rip + 27#64 + site.displacement) = true) :
    let out := step site.branch (execute examine s)
    out.rip = s.rip + 27#64 + (if site.taken (digit e i.val) then site.displacement else 0#64) ∧
      out.mem = s.mem ∧ out.ms = none ∧ out.regs.get .rax = BitVec.ofNat 64 (digit e i.val) := by
  let ready := execute examine s
  obtain ⟨d, zeroFlag, pc, memory, readyLive⟩ := examine_effect s e i live index literal
  change Cc.e.eval ready.flags = _ at zeroFlag
  rw [digit_zero] at zeroFlag
  have test : site.condition.eval ready.flags = site.taken (digit e i.val) := by
    cases site
    · change (!Cc.e.eval ready.flags) = _
      rw [zeroFlag]
      rfl
    · exact zeroFlag
  have readyPC : ready.rip = s.rip + 25#64 := pc
  change (step site.branch ready).rip = _ ∧ _
  rw [DigitSite.branch, step_jcc _ _ readyLive (by intro _; simpa [pc, BitVec.add_assoc] using target), test]
  cases taken : site.taken (digit e i.val)
  all_goals
    simp [pc, memory, readyLive, d, BitVec.add_assoc]

end Crypto.BlsFpPow.X86_64
