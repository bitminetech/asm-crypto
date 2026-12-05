import Proofs.BlsFpPow.X86PrecomputeStep
import Proofs.BlsFpPow.X86DigitBranch
import Proofs.BlsFpPow.ExponentLayout

namespace Crypto.BlsFpPow.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul (limbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted localAccesses execute_append move move_effect)
open Crypto.Kzg.FrInverse.X86_64 (tableOperand tableLoad load_effect)
open Crypto.X25519.Invert.X86_64 (shiftByCL)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)

def Invocation.exponentWords {base : Val} (c : Invocation base) : Words :=
  Crypto.BlsFpMul.X86_64.readLimbs c.cpu.mem (exponentArea c.cpu).base

theorem input_exponent_limb {base : Val} (c : Invocation base) (i : Fin 6) :
    c.cpu.mem.readSize .q ((exponentArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (limbs c.exponentWords)[i.val]'(by simpa [limbs] using i.isLt) := by
  fin_cases i <;> simp [Invocation.exponentWords, Crypto.BlsFpMul.X86_64.readLimbs, limbs]

theorem exponent_available {base : Val} (c : Invocation base) {s : Cpu} (frame : TableFrame c s) (i : Fin 96) :
    s.mem.readSize .q (tableAddress s i.val) = exponentWord c.exponentWords.value (i.val / 16) ∧
      DataPermitted c.authority ⟨false, tableAddress s i.val, 8⟩ := by
  let word : Fin 6 := ⟨i.val / 16, by have := i.isLt; omega⟩
  have fits : 8 * (i.val / 16) + 8 ≤ (exponentArea c.cpu).bytes := by change _ ≤ 48; have := i.isLt; omega
  unfold tableAddress
  rw [frame.exponent]
  refine ⟨?_, word_access _ _ false _ c.exponent.extent fits c.exponent.read⟩
  have fromInput := read_word_eq (frame.external.on c.stackExponent) c.exponent.extent _ fits
  exact fromInput.trans ((input_exponent_limb c word).trans (exponent_from_limbs c.exponentWords word).symm)

theorem load_address {s : Cpu} (i : Fin 96) (active : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) :
    let t := step selectLimb (step (move .rcx .r12) s)
    tableOperand.addr t (t.rip + 5#64) = tableAddress s i.val := by
  let u := step (move .rcx .r12) s
  let t := step selectLimb u
  have move := move_effect s .rcx .r12 active
  have moved : u.ms = none := (congrArg Cpu.ms move).trans active
  obtain ⟨word, _, _, base, _, _⟩ := select_limb_effect u moved
  have count : u.regs.get .rcx = BitVec.ofNat 64 i.val := by
    rw [show u = _ from move, Regs.get_set_same, index]
  have pointer : u.regs.get .rbp = s.regs.get .rbp := by
    rw [show u = _ from move, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ .rbp)]
  have offsets : ∀ k : Fin 96, (BitVec.ofNat 64 k.val >>> 4) * 8#64 = BitVec.ofNat 64 (8 * (k.val / 16)) := by
    decide +kernel
  change tableOperand.addr t (t.rip + 5#64) = _
  simp only [tableOperand, Ea.addr, Ea.offset, Scale.toVal, Option.isSome_some, Option.isSome_none,
    Bool.true_and, Bool.false_and, Bool.false_eq_true, if_false, BitVec.add_zero]
  rw [base, pointer, word, count]
  change s.regs.get .rbp + (BitVec.ofNat 64 i.val >>> 4) * 8#64 + 0#64 = _
  rw [offsets i, BitVec.add_zero]
  rfl

def DigitSite.code (site : DigitSite) : List Instr := examine ++ [site.branch]

set_option maxRecDepth 16000 in
theorem DigitSite.checked (site : DigitSite) : checkedFragment site.offset site.code = true := by
  cases site <;> decide +kernel

private theorem empty_data {a : Authority} (s : Cpu) (i : Instr) (shape : localAccesses s i = some []) :
    ∃ data, localAccesses s i = some data ∧ ∀ d ∈ data, DataPermitted a d :=
  ⟨[], shape, by simp⟩

theorem DigitSite.grants (site : DigitSite) {a : Authority} {s : Cpu} (i : Fin 96) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : DataPermitted a ⟨false, tableAddress s i.val, 8⟩) : DataGrants a site.code s := by
  let t := step selectLimb (step (move .rcx .r12) s)
  have address : tableOperand.addr t (t.rip + 5#64) = tableAddress s i.val :=
    load_address i live index
  have load : ∃ data, localAccesses t tableLoad = some data ∧ ∀ d ∈ data, DataPermitted a d := by
    refine ⟨[⟨false, tableAddress s i.val, 8⟩], ?_, ?_⟩
    · change some [(⟨false, tableOperand.addr t (t.rip + 5#64), 8⟩ : Crypto.ARM64.Imported.DataAccess)] = _
      rw [address]
    · intro d atLoad
      exact List.mem_singleton.mp atLoad ▸ read
  cases site <;> exact ⟨empty_data _ _ rfl, empty_data _ _ rfl, load,
    empty_data _ _ rfl, empty_data _ _ rfl, empty_data _ _ rfl, empty_data _ _ rfl,
    empty_data _ _ rfl, trivial⟩

def DigitSite.result (site : DigitSite) (s : Cpu) : Cpu := step site.branch (execute examine s)

theorem DigitSite.replay_exact (site : DigitSite) {base : Val} (c : Invocation base) {s : Cpu}
    (frame : TableFrame c s) (i : Fin 96) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (code : loaded x86Instructions base s)
    (target : canonical (s.rip + 27#64 + site.displacement) = true) :
    WrapperReplay base c.authority s (publicEvents site.code s) (site.result s) ∧
      (site.result s).rip = s.rip + 27#64 + (if site.taken (digit c.exponentWords.value i.val) then site.displacement else 0#64) ∧
      (site.result s).mem = s.mem ∧ (site.result s).ms = none ∧
      (site.result s).regs.get .rax = BitVec.ofNat 64 (digit c.exponentWords.value i.val) := by
  obtain ⟨literal, grant⟩ := exponent_available c frame i
  have result := examine_branch site s c.exponentWords.value i frame.active index literal target
  have effect : execute site.code s = site.result s := by
    rw [DigitSite.code, execute_append]
    rfl
  have live : (execute site.code s).ms = none := effect.symm ▸ result.2.2.1
  have run := replay_fragment_events site.checked pc code c.wrapperRights (site.grants i frame.active index grant) live
  exact ⟨effect ▸ run, result⟩

theorem DigitSite.replay (site : DigitSite) {base : Val} (c : Invocation base) {s : Cpu}
    (frame : TableFrame c s) (i : Fin 96) (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (code : loaded x86Instructions base s)
    (target : canonical (s.rip + 27#64 + site.displacement) = true) :
    (∃ events, WrapperReplay base c.authority s events (site.result s)) ∧
      (site.result s).rip = s.rip + 27#64 + (if site.taken (digit c.exponentWords.value i.val) then site.displacement else 0#64) ∧
      (site.result s).mem = s.mem ∧ (site.result s).ms = none ∧
      (site.result s).regs.get .rax = BitVec.ofNat 64 (digit c.exponentWords.value i.val) := by
  obtain ⟨path, correct⟩ := site.replay_exact c frame i index pc code target
  exact ⟨⟨_, path⟩, correct⟩

end Crypto.BlsFpPow.X86_64
