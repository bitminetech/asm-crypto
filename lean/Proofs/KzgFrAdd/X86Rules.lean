import Proofs.KzgFrAdd.X86Serial
import Proofs.KzgFrSub.X86Rules
import Proofs.ModularAdd.X86Access
import Proofs.Poly1305.X86LeafPath

namespace Crypto.Kzg.FrAdd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf)
open Crypto.ChaCha20.X86_64 (fromReg relative execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.P256.ModAdd.X86_64 (dataAccesses)
open Crypto.Kzg.FrSub.X86_64 (Site)

def siteAccess (base : Val) (s : Cpu) : Site → List DataAccess
  | .plain => []
  | .left off => [⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩]
  | .right off => [⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, 8⟩]
  | .pool off => [⟨false, (base + BitVec.ofNat 64 x86ModulusOffset) + BitVec.ofNat 64 off, 8⟩]
  | .store off => [⟨true, s.regs.get .rdx + BitVec.ofNat 64 off, 8⟩]
  | .link => [⟨false, s.regs.get .rsp, 8⟩]

def siteTable : List (Nat × (Instr × Site)) :=
  [0, 3, 7, 11, 15, 18, 22, 26, 30, 33, 36, 39, 42, 49, 56, 63, 70, 74, 78, 82, 86, 89, 93, 97, 101, 103].zip <|
  program.zip [.left 0, .left 8, .left 16, .left 24, .right 0, .right 8, .right 16, .right 24,
    .plain, .plain, .plain, .plain, .pool 0, .pool 8, .pool 16, .pool 24,
    .plain, .plain, .plain, .plain, .store 0, .store 8, .store 16, .store 24, .plain, .link]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem site_sound (off : Nat) (i : Instr) (site : Site) (s : Cpu) (base : Val)
    (member : (off, i, site) ∈ siteTable) (pc : s.rip = base + BitVec.ofNat 64 off) :
    dataAccesses s i = some (siteAccess base s site) ∧
      (match site with
      | .left j | .right j => off < 30 ∧ j + 8 ≤ 32
      | .pool off | .store off => off + 8 ≤ 32
      | _ => True) := by
  simp only [siteTable, program, sumCode, loadInputs, saveSum, subtractModulus, selectResult, stores, clearStatus,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.zip_cons_cons,
    List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have ho := congrArg Prod.fst h
    have hi := congrArg (fun p => p.2.1) h
    have hs := congrArg (fun p => p.2.2) h
    dsimp only at ho hi hs
    subst off
    subst i
    subst site
    simp (config := {decide := true}) [siteAccess, dataAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
      loadWord, saveWord, pool,
      fromReg, relative, Ea.addr, Ea.offset, pc, BitVec.add_assoc, x86ModulusOffset,
      Crypto.ChaCha20.X86_64.returnInstr]

def keeps (i : Instr) (r : GPR) : Bool :=
  match i.op with
  | .mov _ (.reg d _) _ | .bin _ _ (.reg d _) _ | .shift _ _ (.reg d _) _
  | .un _ _ (.reg d _) | .cmov _ _ d _ => decide (d ≠ r)
  | _ => true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem body_context (i : Instr) (mem : i ∈ body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r, keeps i r = true → (step i s).regs.get r = s.regs.get r := by
  simp only [body, sumCode, loadInputs, saveSum, subtractModulus, selectResult, stores, clearStatus, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with
    eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq | eq
  all_goals
    subst i
    refine ⟨?_, ?_⟩
    · simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, relative, Operand.locked, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem]
    · intro r kept
      simp only [keeps, loadWord, saveWord, relative, clearStatus, decide_eq_true_eq] at kept
      simp (config := {decide := true}) [step, Cpu.stopped, live, loadWord, saveWord, relative, Operand.locked, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
        Cpu.setFlags, Cpu.undefBit, Cpu.writeMem, Regs.get_set_ne, kept]

end Crypto.Kzg.FrAdd.X86_64
