import Proofs.BlsFpNeg.X86StandardStatus
import Proofs.BlsFpNeg.X86StandardForms
import Proofs.Poly1305.X86LeafPath

namespace Crypto.BlsFpNeg.X86_64.Standard.ActualRules

open Crypto.BlsFpNeg Crypto.BlsFpNeg.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
inductive Site where
  | plain
  | readInput (offset : Nat)
  | readConstant (offset : Nat)
  | store (offset : Nat)
  | link
  deriving DecidableEq

def siteAccess (base : Val) (s : Cpu) : Site → List DataAccess
  | .plain => []
  | .readInput off => [⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, 8⟩]
  | .readConstant off => [⟨false, (base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 off, 8⟩]
  | .store off => [⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩]
  | .link => [⟨false, s.regs.get .rsp, 8⟩]

def actualProgram : List Instr := body ++ [zeroStatus, Crypto.ChaCha20.X86_64.returnInstr]

def siteTable : List (Nat × (Instr × Site)) :=
  [9, 12, 16, 20, 24, 28, 32, 35, 38, 45, 52, 59, 66, 73,
   80, 83, 87, 91, 95, 99, 103, 106, 109, 112, 115, 118, 121, 124, 128, 132, 136, 140, 144, 146].zip <|
  actualProgram.zip [
    .readInput 0, .readInput 8, .readInput 16, .readInput 24, .readInput 32, .readInput 40, .plain, .plain,
    .readConstant 0, .readConstant 8, .readConstant 16, .readConstant 24, .readConstant 32, .readConstant 40,
    .readInput 0, .readInput 8, .readInput 16, .readInput 24, .readInput 32, .readInput 40,
    .plain, .plain, .plain, .plain, .plain, .plain,
    .store 0, .store 8, .store 16, .store 24, .store 32, .store 40, .plain, .link]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem site_sound (off : Nat) (i : Instr) (site : Site) (s : Cpu) (base : Val)
    (member : (off, i, site) ∈ siteTable) (pc : s.rip = base + BitVec.ofNat 64 off) :
    localAccesses s i = some (siteAccess base s site) ∧
      (match site with
      | .readInput off | .readConstant off | .store off => off + 8 ≤ 48
      | _ => True) := by
  simp only [siteTable, actualProgram, body, testZero, loadConstants, difference, mask, stores,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have ho := congrArg Prod.fst h
    have hi := congrArg (fun p => p.2.1) h
    have hs := congrArg (fun p => p.2.2) h
    dsimp only at ho hi hs
    subst off
    subst i
    subst site
    simp (config := {decide := true}) [siteAccess, localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      loadWord, saveWord, orWord, copyConstant, Crypto.Poly1305.X86_64.localAccesses,
      fromReg, Ea.addr, Ea.offset, pc, BitVec.add_assoc, x86ModulusOffset, zeroStatus, Crypto.BlsFpNeg.StandardImage.x86ModulusOffset,
      Crypto.ChaCha20.X86_64.returnInstr]

abbrev clobbers : List GPR := [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11]

def keeps (i : Instr) (r : GPR) : Bool :=
  match i.op with
  | .mov _ (.reg d _) _ | .bin _ _ (.reg d _) _ | .shift _ _ (.reg d _) _
  | .un _ _ (.reg d _) => decide (d ≠ r)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem body_context (i : Instr) (mem : i ∈ body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r, keeps i r = true → (step i s).regs.get r = s.regs.get r := by
  simp only [body, testZero, loadConstants, difference, mask, stores, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    subst i
    refine ⟨?_, ?_⟩
    · simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, copyConstant, orWord, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem]
    · intro r kept
      simp only [keeps, loadWord, saveWord, copyConstant, orWord, decide_eq_true_eq] at kept
      simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, copyConstant, orWord, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem, Regs.get_set_ne, kept]

theorem keeps_unclobbered (i : Instr) (mem : i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    keeps i r = true := by
  have all : ∀ r : GPR, r ∉ clobbers → body.all (fun op => keeps op r) = true := by
    intro reg keep
    cases reg <;> simp [clobbers] at keep <;> decide +kernel
  exact List.all_eq_true.mp (all r kept) i mem

end Crypto.BlsFpNeg.X86_64.Standard.ActualRules
