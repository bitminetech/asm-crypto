import Proofs.BlsFpPow.RISCVStandardPurePath
import Proofs.BlsFpPow.RISCVStandardControl

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute examine examine_effect exponentAddress)

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (scalar)

inductive DigitSite where
  | scan | round

def DigitSite.offset : DigitSite → Nat
  | .scan => 156
  | .round => 312

def DigitSite.displacement : DigitSite → Addr
  | .scan => 46#64
  | .round => 54#64

def DigitSite.condition : DigitSite → Crypto.RISCV64.Branch
  | .scan => .ne
  | .round => .eq

def DigitSite.branch (site : DigitSite) : Op :=
  .core (scalar (.branch site.condition 21 0 site.displacement) 4)

def DigitSite.inspection (site : DigitSite) : List Op := examine ++ [site.branch]

def DigitSite.taken (site : DigitSite) (value : Nat) : Bool :=
  match site with
  | .scan => value != 0
  | .round => value == 0

def DigitSite.out (site : DigitSite) (s : CPU) : CPU := site.branch.step (execute examine s)

private theorem branch_select (site : DigitSite) (d : Nat) (fits : d < 16) :
    site.condition.taken (BitVec.ofNat 64 d) (0 : Addr) = site.taken d := by
  have verified : ∀ x : Fin 16,
      Crypto.RISCV64.Branch.ne.taken (BitVec.ofNat 64 x.val) 0#64 = (x.val != 0) ∧
      Crypto.RISCV64.Branch.eq.taken (BitVec.ofNat 64 x.val) 0#64 = (x.val == 0) := by decide +kernel
  cases site
  · exact (verified ⟨d, fits⟩).1
  · exact (verified ⟨d, fits⟩).2

theorem DigitSite.branch_fetch (site : DigitSite) : FetchOnly site.branch := by
  cases site <;> exact ⟨fun _ => rfl, by decide⟩

set_option maxRecDepth 16000 in
theorem DigitSite.layout (site : DigitSite) :
    (addresses site.inspection site.offset).map parse = site.inspection.map some ∧
      site.offset % 2 = 0 ∧ site.offset + 28 ≤ Crypto.Keccak256.byteLength Crypto.BlsFpPow.Standard.riscvInstructions + 2 := by
  cases site <;> decide +kernel

private theorem inspect_branch_fields (site : DigitSite) (ready : CPU) {d : Nat}
    (value : ready.reg 21 = BitVec.ofNat 64 d) (fits : d < 16) :
    (site.branch.step ready).pc = ready.pc + (if site.taken d then site.displacement else 4#64) ∧
      (site.branch.step ready).regs = ready.regs ∧ (site.branch.step ready).mem = ready.mem := by
  have step : site.branch.step ready =
      (if site.condition.taken (ready.reg 21) (ready.reg 0)
        then {ready with pc := ready.pc + site.displacement} else ready.advance 4) := rfl
  rw [step, value, Crypto.RISCV64.reg_zero, branch_select site d fits]
  cases site.taken d <;> exact ⟨rfl, rfl, rfl⟩

theorem DigitSite.effect (site : DigitSite) (s : CPU) (e : Nat) (i : Fin 96)
    (index : s.reg 19 = BitVec.ofNat 64 i.val)
    (word : s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16)) :
    let out := site.out s
    out.pc = s.pc + 24#64 + (if site.taken (digit e i.val) then site.displacement else 4#64) ∧
      out.reg 21 = BitVec.ofNat 64 (digit e i.val) ∧ out.reg 19 = s.reg 19 ∧
      out.reg 18 = s.reg 18 ∧ out.reg 9 = s.reg 9 ∧ out.reg 2 = s.reg 2 ∧ out.mem = s.mem := by
  have ready := examine_effect s e i index word
  have ⟨branch, regs, mem⟩ := inspect_branch_fields site (execute examine s) ready.value (digit_bound _ _)
  have held (r : Crypto.RISCV64.Reg) : (site.out s).reg r = (execute examine s).reg r := by
    change (site.branch.step (execute examine s)).reg r = _
    simp only [Crypto.RISCV64.CPU.reg, regs]
  refine ⟨?_, (held _).trans ready.value, (held _).trans ready.index, (held _).trans ready.address,
    (held _).trans ready.result, (held _).trans ready.stack, mem.trans ready.memory⟩
  unfold DigitSite.out
  rw [branch, ready.pc]

end Crypto.BlsFpPow.RISCV64.Standard
