import Proofs.BlsFpAdd.X86StandardEntry
import Proofs.ModularAdd.X86Replay

namespace Crypto.BlsFpAdd.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf)
open Crypto.ChaCha20.X86_64 (fromReg relative execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.BlsFpSub.X86_64 (inputs)
open Crypto.P256.ModAdd.X86_64 (dataAccesses)
inductive Site where
  | plain
  | left (offset : Nat)
  | right (offset : Nat)
  | pool (offset : Nat)
  | saved (offset : Nat)
  | store (offset : Nat)
  | link
  deriving DecidableEq

def siteAccess (base : Val) (s : Cpu) : Site → List DataAccess
  | .plain => []
  | .left off => [⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, 8⟩]
  | .right off => [⟨false, s.regs.get .rdx + BitVec.ofNat 64 off, 8⟩]
  | .pool off => [⟨false, (base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 off, 8⟩]
  | .saved off => [⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩]
  | .store off => [⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩]
  | .link => [⟨false, s.regs.get .rsp, 8⟩]

def siteTable : List (Nat × (Instr × Site)) :=
  [12, 15, 19, 23, 27, 31,
   35, 38, 42, 46, 50, 54, 58,
   61, 64, 68, 72, 76, 80,
   84, 91, 98, 105, 112, 119, 126,
   130, 134, 139, 144, 149, 154,
   159, 162, 166, 170, 174, 178, 182, 184].zip <|
  program.zip
  [.left 0, .left 8, .left 16, .left 24, .left 32, .left 40,
   .right 0, .right 8, .right 16, .right 24, .right 32, .right 40, .plain,
   .store 0, .store 8, .store 16, .store 24, .store 32, .store 40,
   .pool 0, .pool 8, .pool 16, .pool 24, .pool 32, .pool 40, .plain,
   .saved 0, .saved 8, .saved 16, .saved 24, .saved 32, .saved 40,
   .store 0, .store 8, .store 16, .store 24, .store 32, .store 40, .plain, .link]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem site_sound (off : Nat) (i : Instr) (site : Site) (s : Cpu) (base : Val)
    (member : (off, i, site) ∈ siteTable) (pc : s.rip = base + BitVec.ofNat 64 off) :
    dataAccesses s i = some (siteAccess base s site) ∧
      (match site with
      | .left j | .right j => off < 61 ∧ j + 8 ≤ 48
      | .pool off | .saved off | .store off => off + 8 ≤ 48
      | _ => True) := by
  simp only [siteTable, program, code, body, inputs, additions, stores, reduce, select,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, zeroStatus] at member
  rcases member with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have ho := congrArg Prod.fst h
    have hi := congrArg (fun p => p.2.1) h
    have hs := congrArg (fun p => p.2.2) h
    dsimp only at ho hi hs
    subst off
    subst i
    subst site
    simp (config := {decide := true}) [siteAccess, dataAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      modulusAt,
      loadWord, saveWord,
      fromReg, relative, Ea.addr, Ea.offset, pc, BitVec.add_assoc, x86ModulusOffset, Crypto.BlsFpAdd.StandardImage.x86ModulusOffset,
      Crypto.ChaCha20.X86_64.returnInstr]

def keeps (i : Instr) (r : GPR) : Bool :=
  match i.op with
  | .mov _ (.reg d _) _ | .bin _ _ (.reg d _) _ | .shift _ _ (.reg d _) _
  | .un _ _ (.reg d _) => decide (d ≠ r)
  | .cmov _ _ d _ => decide (d ≠ r)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem body_context (i : Instr) (mem : i ∈ body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r, keeps i r = true → (step i s).regs.get r = s.regs.get r := by
  simp only [body, inputs, additions, stores, reduce, select, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    subst i
    refine ⟨?_, ?_⟩
    · cases flag : s.flags.cf <;>
        simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, relative, modulusAt,
          Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.writeMem, Cc.eval, flag]
    · intro r kept
      simp only [keeps, loadWord, saveWord, relative, decide_eq_true_eq] at kept
      cases flag : s.flags.cf <;>
        simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, relative, modulusAt,
          Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Cpu.writeMem, Regs.get_set_ne,
          Cc.eval, flag, kept]

end Crypto.BlsFpAdd.X86_64.Standard

namespace Crypto.BlsFpAdd.X86_64.Standard

open X86

def clobbers : List GPR := [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11]

set_option maxRecDepth 8192 in
theorem keeps_unclobbered (i : Instr) (member : i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    keeps i r = true := by
  cases r
  all_goals try (simp [clobbers, GPR.noConfusion] at kept; done)
  all_goals
    refine (List.all_eq_true (p := fun op => keeps op _)).mp ?_ i member
    decide +kernel

end Crypto.BlsFpAdd.X86_64.Standard
