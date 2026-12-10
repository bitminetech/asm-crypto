import Proofs.Ed25519Freeze.X86Serial
import Proofs.Ed25519Freeze.X86Forms
import Proofs.Poly1305.X86LeafPath

namespace Crypto.Ed25519.Freeze.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)


def readsInput (i : Instr) : Bool :=
  match i.op with
  | .mov .q (.reg _ false) (.mem ea) => ea.base == some .rdi
  | _ => false

inductive Site where
  | plain
  | readLeft (offset : Nat)
  | store (offset : Nat)
  | link

def siteAccess (s : Cpu) : Site → List DataAccess
  | .plain => []
  | .readLeft off => [⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩]
  | .store off => [⟨true, s.regs.get .rsi + BitVec.ofNat 64 off, 8⟩]
  | .link => [⟨false, s.regs.get .rsp, 8⟩]

def siteTable : List (Instr × Site) :=
  program.zip [
    .readLeft 0, .readLeft 8, .readLeft 16, .readLeft 24,
    .plain, .plain, .plain, .plain, .plain, .plain, .plain, .plain,
    .plain, .plain, .plain, .plain, .plain, .plain, .plain, .plain,
    .plain, .plain, .plain, .plain, .plain, .plain, .plain, .plain,
    .plain, .plain, .plain, .plain, .plain,
    .store 0, .store 8, .store 16, .store 24, .plain, .link]

theorem siteTable_ops : siteTable.map Prod.fst = program := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem site_sound (i : Instr) (site : Site) (s : Cpu) (member : (i, site) ∈ siteTable) :
    localAccesses s i = some (siteAccess s site) ∧
      (match site with
      | .readLeft off => off + 8 ≤ 32 ∧ readsInput i = true
      | .store off => off + 8 ≤ 32
      | _ => True) := by
  simp only [siteTable, program, loads, fold, addOffset, select, stores, List.append_assoc] at member
  simp only [List.zip_cons_cons, List.zip_nil_right, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have hi := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    dsimp only at hi hs
    subst i
    subst site
    simp (config := {decide := true}) [siteAccess, localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord, saveWord,
      copy, shr63, btr63, adcZero, zeroStatus, Crypto.Poly1305.X86_64.localAccesses, fromReg, Ea.addr, Ea.offset,
      Crypto.ChaCha20.X86_64.returnInstr]

theorem site_input (i : Instr) (off : Nat) (h : (i, .readLeft off) ∈ siteTable) :
    readsInput i = true :=
  (site_sound i (.readLeft off) default h).2.2

abbrev clobbers : List GPR := [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11]

def keeps (i : Instr) (r : GPR) : Bool :=
  match i.op with
  | .mov _ (.reg d _) _ | .bin _ _ (.reg d _) _ | .shift _ _ (.reg d _) _
  | .bit _ _ (.reg d _) _ | .cmov _ _ d _ | .imulr _ d _ _ => decide (d ≠ r)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem body_context (i : Instr) (mem : i ∈ body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r, keeps i r = true → (step i s).regs.get r = s.regs.get r := by
  simp only [body, loads, fold, addOffset, select, stores,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    subst i
    refine ⟨?_, ?_⟩
    · simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, copy,
        shr63, btr63, adcZero, zeroStatus, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem, Flags.shiftCount]
    · intro r kept
      simp only [keeps, loadWord, saveWord, copy, shr63, btr63, adcZero, zeroStatus, decide_eq_true_eq] at kept
      simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, copy,
        shr63, btr63, adcZero, zeroStatus, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem, Flags.shiftCount, Regs.get_set_ne, kept]

theorem keeps_unclobbered (i : Instr) (mem : i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    keeps i r = true := by
  have all : ∀ r : GPR, r ∉ clobbers → body.all (fun op => keeps op r) = true := by
    intro reg keep
    cases reg <;> simp [clobbers] at keep <;> decide +kernel
  exact List.all_eq_true.mp (all r kept) i mem

end Crypto.Ed25519.Freeze.X86_64
