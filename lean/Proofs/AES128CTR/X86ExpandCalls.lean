import Proofs.AES128CTR.X86ExpandScratch
import Proofs.AES128CTR.X86EncryptTranspose

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

inductive SubWordCall
  | forward | substitution | inverse

def SubWordCall.offset : SubWordCall → Nat
  | .forward => 0xb2
  | .substitution => 0xc6
  | .inverse => 0xd3

def SubWordCall.width : SubWordCall → Nat
  | .forward => 15
  | .substitution => 8
  | .inverse => 15

def SubWordCall.displacement : SubWordCall → Val
  | .forward => 0x23a#64
  | .substitution => 0x7ad#64
  | .inverse => 0x219#64

def SubWordCall.callee : SubWordCall → Nat
  | .forward | .inverse => bitsliceOffset
  | .substitution => sboxOffset

def SubWordCall.next (site : SubWordCall) : Nat := site.offset + site.width + 5

def subWordLea : Instr := ⟨.lea .q .rdi {base := some .rsp, disp := 176#64}, 8⟩

def SubWordCall.arguments : SubWordCall → List Instr
  | .forward => [subWordLea, bitsliceDirectionArgument 0x13af#64]
  | .substitution => [subWordLea]
  | .inverse => [subWordLea, bitsliceDirectionArgument 0x1396#64]

def SubWordCall.call (site : SubWordCall) : Instr := ⟨.call (.rel site.displacement), 5⟩

def SubWordCall.mode (site : SubWordCall) (s : Cpu) : Val :=
  match site with
  | .forward => s.rip + 15#64 + 0x13af#64
  | .substitution => s.regs.get .rsi
  | .inverse => s.rip + 15#64 + 0x1396#64

theorem expand_calls_code_bound :
    ((expandInstructions.drop 28).take 3).mapM decodeChunk = some (SubWordCall.forward.arguments ++ [SubWordCall.forward.call]) ∧
    ((expandInstructions.drop 31).take 2).mapM decodeChunk = some (SubWordCall.substitution.arguments ++ [SubWordCall.substitution.call]) ∧
    ((expandInstructions.drop 33).take 3).mapM decodeChunk = some (SubWordCall.inverse.arguments ++ [SubWordCall.inverse.call]) := by
  decide +kernel

private theorem expand_callee_address (site : SubWordCall) :
    BitVec.ofNat 64 (expandOffset + site.next) + site.displacement = BitVec.ofNat 64 site.callee := by
  cases site <;> decide +kernel

private theorem expand_pc_plus (base : Val) (offset delta : Nat) :
    expandPC base offset + BitVec.ofNat 64 delta = expandPC base (offset + delta) := by
  rw [expandPC, expandPC, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]

private theorem subword_lea_effect (s : Cpu) (live : s.ms = none) :
    step subWordLea s = {s with regs := s.regs.set .rdi (subWordBuffer s), rip := s.rip + 8#64} := by
  rw [subWordLea, step_lea _ _ _ live rfl]
  simp [Ea.offset, subWordBuffer, Value.writeView_q, BitVec.add_comm]

theorem subword_arguments_effect (s : Cpu) (site : SubWordCall) (live : s.ms = none) :
    let out := execute site.arguments s
    out.regs.get .rdi = subWordBuffer s ∧ out.regs.get .rsi = site.mode s ∧
    (∀ r, r ≠ .rdi → r ≠ .rsi → out.regs.get r = s.regs.get r) ∧
    out.mem = s.mem ∧ out.rip = s.rip + BitVec.ofNat 64 site.width ∧ out.ms = none := by
  cases site
  case forward =>
    simp only [SubWordCall.arguments, execute, List.foldl_cons, List.foldl_nil]
    rw [subword_lea_effect s live, bitslice_direction_argument_effect _ _ (by exact live)]
    simp (config := {decide := true}) [SubWordCall.mode, SubWordCall.width, Cpu.getReg,
      Value.writeView, Value.trunc, Size.mask, Regs.get_set_ne, BitVec.add_assoc, live]
    intro r a b
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm b), Regs.get_set_ne _ _ _ _ (Ne.symm a)]
  case substitution =>
    simp only [SubWordCall.arguments, execute, List.foldl_cons, List.foldl_nil]
    rw [subword_lea_effect s live]
    simp (config := {decide := true}) [SubWordCall.mode, SubWordCall.width, Regs.get_set_ne, live]
    intro r a _
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm a)]
  case inverse =>
    simp only [SubWordCall.arguments, execute, List.foldl_cons, List.foldl_nil]
    rw [subword_lea_effect s live, bitslice_direction_argument_effect _ _ (by exact live)]
    simp (config := {decide := true}) [SubWordCall.mode, SubWordCall.width, Regs.get_set_ne, BitVec.add_assoc, live]
    intro r a b
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm b), Regs.get_set_ne _ _ _ _ (Ne.symm a)]

def enterSubWordCall (s : Cpu) (site : SubWordCall) : Cpu := step site.call (execute site.arguments s)

theorem enter_subword_call_effect (base : Val) (s : Cpu) (site : SubWordCall) (live : s.ms = none)
    (pc : s.rip = expandPC base site.offset) (target : canonical (base + BitVec.ofNat 64 site.callee) = true) :
    let out := enterSubWordCall s site
    EncryptCallEffect s out (expandPC base site.next) (base + BitVec.ofNat 64 site.callee) ∧
    out.regs.get .rdi = subWordBuffer s ∧ out.regs.get .rsi = site.mode s ∧
    (∀ r, r ≠ .rdi → r ≠ .rsi → r ≠ .rsp → out.regs.get r = s.regs.get r) := by
  let args := execute site.arguments s
  obtain ⟨buffer, mode, regs, memory, cursor, active⟩ := subword_arguments_effect s site live
  have ret : args.rip + 5#64 = expandPC base site.next := by
    rw [cursor, pc, expand_pc_plus, expand_pc_plus]
    rfl
  have dest : args.rip + 5#64 + site.displacement = base + BitVec.ofNat 64 site.callee := by
    rw [ret, expandPC, BitVec.add_assoc, expand_callee_address]
  obtain ⟨position, stack, mem, running, keep⟩ := aes_direct_call_effect args site.displacement active (by rwa [dest])
  have oldStack := regs .rsp (by decide) (by decide)
  dsimp only [enterSubWordCall, SubWordCall.call]
  refine ⟨⟨position.trans dest, ?_, ?_, running⟩, (keep _ (by decide)).trans buffer, (keep _ (by decide)).trans mode, ?_⟩
  · rw [stack, oldStack]
    rfl
  · rw [mem, oldStack, ret, memory]
    rfl
  · intro r a b c
    exact (keep r c).trans (regs r a b)

end Crypto.AES128CTR.X86_64
