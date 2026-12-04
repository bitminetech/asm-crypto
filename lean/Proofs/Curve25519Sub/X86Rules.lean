import Proofs.Curve25519Sub.X86Serial
import Proofs.Poly1305.X86LeafPath

namespace Crypto.Curve25519Sub.X86_64

open X86 Crypto.Baseline
open Crypto.X25519.Add.X86_64 (loads stores captureCarry restrictCarry)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (ScalarForm ScalarLeaf)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.Poly1305.X86_64 (LocalForm localAccesses loadWord saveWord)

inductive Site where
  | plain
  | readLeft (offset : Nat)
  | readRight (offset : Nat)
  | store (offset : Nat)
  | link

def siteAccess (s : Cpu) : Site → List DataAccess
  | .plain => []
  | .readLeft off => [⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, 8⟩]
  | .readRight off => [⟨false, s.regs.get .rdx + BitVec.ofNat 64 off, 8⟩]
  | .store off => [⟨true, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩]
  | .link => [⟨false, s.regs.get .rsp, 8⟩]

def siteTable : List (Instr × Site) :=
  program.zip [
    .readLeft 0, .readLeft 8, .readLeft 16, .readLeft 24,
    .readRight 0, .readRight 8, .readRight 16, .readRight 24,
    .plain, .plain, .plain, .plain, .plain, .plain, .plain, .plain, .plain,
    .store 0, .store 8, .store 16, .store 24, .link]

theorem siteTable_ops : siteTable.map Prod.fst = program := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3800000 in
theorem site_sound (i : Instr) (site : Site) (s : Cpu) (member : (i, site) ∈ siteTable) :
    localAccesses s i = some (siteAccess s site) ∧
      (match site with
      | .readLeft off | .readRight off | .store off => off + 8 ≤ 32
      | _ => True) := by
  simp only [siteTable, program, loads, difference, foldWords, foldLow, stores, List.append_assoc] at member
  simp only [siteTable, List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  all_goals
    have hi := congrArg Prod.fst h
    have hs := congrArg Prod.snd h
    dsimp only at hi hs
    subst i
    subst site
    simp (config := {decide := true}) [siteAccess, localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadWord, saveWord,
      captureCarry, restrictCarry, foldLow, fromReg, Ea.addr, Ea.offset,
      BitVec.add_assoc, Crypto.ChaCha20.X86_64.returnInstr]

private def scalarShape : X86.Op → Option ScalarForm
  | .mov sz dst src => some (.mov sz dst src)
  | .bin k sz dst src => some (.bin k sz dst src)
  | .ret => some .ret
  | _ => none

set_option maxRecDepth 8192 in
theorem scalar_local (i : Instr) (member : i ∈ program) : ScalarLeaf i := by
  have checked : program.all (fun op => (scalarShape op.op).isSome) = true := by decide +kernel
  have existsForm := List.all_eq_true.mp checked i member
  have sound (f : ScalarForm) (h : scalarShape i.op = some f) : i.op = f.op := by
    unfold scalarShape at h
    split at h <;> simp_all [ScalarForm.op]
    all_goals subst f <;> rfl
  cases got : scalarShape i.op with
  | none => simp [got] at existsForm
  | some f => exact ⟨f, sound f got⟩

instance lawfulGPR : LawfulBEq GPR where
  rfl := by intro r; cases r <;> rfl
  eq_of_beq := by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h

abbrev clobbers : List GPR := [.rax, .r8, .r9, .r10, .r11]

private def writesLocally : Operand → Bool
  | .reg r _ => decide (r ∈ clobbers)
  | .mem _ => true
  | .imm _ => false

private def activeOp (op : X86.Op) : Bool :=
  !op.lockIllegal &&
    (match op with
    | .mov _ dst src | .bin _ _ dst src => wellFormed2 dst src && writesLocally dst
    | _ => false)

private theorem write_regs (s : Cpu) (sz : Size) (pc : Val) (dst : Operand) (v : Val)
    (localWrite : writesLocally dst = true) (r : GPR) (kept : r ∉ clobbers) :
    (s.writeOperand sz pc dst v).ms = s.ms ∧
      (s.writeOperand sz pc dst v).regs.get r = s.regs.get r := by
  cases dst with
  | imm => simp [writesLocally] at localWrite
  | mem => exact ⟨rfl, rfl⟩
  | reg dest high =>
    have neq : dest ≠ r := by
      intro same
      subst r
      change decide (dest ∈ clobbers) = true at localWrite
      exact kept (of_decide_eq_true localWrite)
    refine ⟨rfl, ?_⟩
    simp only [Cpu.writeOperand, Cpu.setReg]
    exact Regs.get_set_ne _ _ _ _ neq

set_option maxRecDepth 8192 in
theorem body_context (i : Instr) (mem : i ∈ body) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ ∀ r ∉ clobbers, (step i s).regs.get r = s.regs.get r := by
  have checked : body.all (fun instr => activeOp instr.op) = true := by decide +kernel
  have act := List.all_eq_true.mp checked i mem
  rcases i with ⟨op, len⟩
  cases op <;> simp only [activeOp, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true, and_false] at act
  case mov sz dst src =>
    obtain ⟨unlocked, valid, loc⟩ := act
    simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true,
      if_false, unlocked, valid, Bool.not_true, Cpu.setRip]
    exact ⟨(write_regs _ _ _ _ _ loc _ (by decide : GPR.rsp ∉ clobbers)).1.trans live,
      fun r kept => (write_regs _ _ _ _ _ loc r kept).2⟩
  case bin k sz dst src =>
    obtain ⟨unlocked, valid, loc⟩ := act
    cases k <;> simp only [step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true,
      if_false, unlocked, valid, Bool.not_true, Cpu.setRip]
    all_goals first
      | exact ⟨live, fun _ _ => rfl⟩
      | exact ⟨(write_regs _ _ _ _ _ loc _ (by decide : GPR.rsp ∉ clobbers)).1.trans live,
          fun r kept => (write_regs _ _ _ _ _ loc r kept).2⟩

end Crypto.Curve25519Sub.X86_64
