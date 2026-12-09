import Proofs.BlsFpSub.X86StandardEntry
import Proofs.ModularAdd.X86Replay
import Proofs.BlsFpNeg.X86Forms
import Proofs.Poly1305.X86LeafPath

namespace Crypto.BlsFpSub.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf)
open Crypto.ChaCha20.X86_64 (fromReg relative execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
inductive Site where
  | plain
  | left (offset : Nat)
  | right (offset : Nat)
  | pool (offset : Nat)
  | store (offset : Nat)
  | link
  deriving DecidableEq

def siteAccess (base : Val) (s : Cpu) : Site → List DataAccess
  | .plain => []
  | .left off => [⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, 8⟩]
  | .right off => [⟨false, s.regs.get .rdx + BitVec.ofNat 64 off, 8⟩]
  | .pool off => [⟨false, (base + BitVec.ofNat 64 Crypto.BlsFpSub.StandardImage.x86ModulusOffset) + BitVec.ofNat 64 off, 8⟩]
  | .store off => [⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩]
  | .link => [⟨false, s.regs.get .rsp, 8⟩]

def siteTable : List (Nat × (Instr × Site)) :=
  [12, 15, 19, 23, 27, 31,
   35, 38, 42, 46, 50, 54,
   58, 61, 68, 71, 74,
   77, 80, 87, 90, 93, 96,
   100, 103, 110, 113, 116, 119,
   123, 126, 133, 136, 139, 142,
   146, 149, 156, 159, 162, 165,
   169, 172, 179, 182, 185, 188,
   192, 194].zip <|
  program.zip
  [.left 0, .left 8, .left 16, .left 24, .left 32, .left 40,
   .right 0, .right 8, .right 16, .right 24, .right 32, .right 40,
   .plain, .pool 0, .plain, .plain, .store 0,
   .plain, .pool 8, .plain, .plain, .plain, .store 8,
   .plain, .pool 16, .plain, .plain, .plain, .store 16,
   .plain, .pool 24, .plain, .plain, .plain, .store 24,
   .plain, .pool 32, .plain, .plain, .plain, .store 32,
   .plain, .pool 40, .plain, .plain, .plain, .store 40,
   .plain, .link]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem site_sound (off : Nat) (i : Instr) (site : Site) (s : Cpu) (base : Val)
    (member : (off, i, site) ∈ siteTable) (pc : s.rip = base + BitVec.ofNat 64 off) :
    localAccesses s i = some (siteAccess base s site) ∧
      (match site with
      | .left j | .right j => off < 61 ∧ j + 8 ≤ 48
      | .pool off | .store off => off + 8 ≤ 48
      | _ => True) := by
  simp only [siteTable, program, code, body, inputs, differences, Crypto.BlsFpSub.X86_64.inputs, Crypto.BlsFpSub.X86_64.differences, firstLimb, carryLimb, maskLimb, zeroStatus,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have ho := congrArg Prod.fst h
    have hi := congrArg (fun p => p.2.1) h
    have hs := congrArg (fun p => p.2.2) h
    dsimp only at ho hi hs
    subst off
    subst i
    subst site
    simp (config := {decide := true}) [siteAccess, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      loadWord, saveWord,
      fromReg, relative, Ea.addr, Ea.offset, pc, BitVec.add_assoc, x86ModulusOffset, Crypto.BlsFpSub.StandardImage.x86ModulusOffset,
      Crypto.ChaCha20.X86_64.returnInstr]

def keeps (i : Instr) (r : GPR) : Bool :=
  match i.op with
  | .mov _ (.reg d _) _ | .bin _ _ (.reg d _) _ | .shift _ _ (.reg d _) _
  | .un _ _ (.reg d _) => decide (d ≠ r)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem body_context (i : Instr) (mem : i ∈ body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r, keeps i r = true → (step i s).regs.get r = s.regs.get r := by
  simp only [body, inputs, differences, Crypto.BlsFpSub.X86_64.inputs, Crypto.BlsFpSub.X86_64.differences, firstLimb, carryLimb, maskLimb, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    subst i
    refine ⟨?_, ?_⟩
    · simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, relative, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem]
    · intro r kept
      simp only [keeps, loadWord, saveWord, relative, decide_eq_true_eq] at kept
      simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, relative, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem, Regs.get_set_ne, kept]

end Crypto.BlsFpSub.X86_64.Standard

namespace Crypto.BlsFpSub.X86_64.Standard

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

end Crypto.BlsFpSub.X86_64.Standard
