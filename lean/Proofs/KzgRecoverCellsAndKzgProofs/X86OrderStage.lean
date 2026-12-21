import Proofs.KzgRecoverCellsAndKzgProofs.X86OrderFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending


def move (b : Block) (s : Cpu) := execute (code b) s
def blockLog (b : Block) (s : Cpu) := rangeEvents (code b) s

def At (c : Context) (b : Block) (s : Cpu) :=
  s.rip = c.base + BitVec.ofNat 64 (offset b)

structure Permit (c : Context) (l : Layout) (v : Input) (u : Cpu) : Prop where
  entry : Entry l v u
  done : canonical (c.base + 173#64) = true
  loop : canonical (c.base + 145#64) = true
  error : canonical (c.base + 1421#64) = true
  restore : canonical (c.base + 1339#64) = true
  start : ∀ s, Passed c l v u s → Grants c .init s
  test : ∀ i s, Cursor c l v u i s → At c .test s → i < v.indices.length → Grants c .test s
  read : ∀ i s, Cursor c l v u i s → At c .compare s → i+1 < v.indices.length → Grants c .compare s
  back : ∀ i s, Cursor c l v u i s → At c .back s → i+1 < v.indices.length → Grants c .back s
  errorCode : ∀ s, Frame c l v u s → At c .reject s → Grants c .reject s

variable {c : Context} {l : Layout} {v : Input} {u w s t : Cpu} {i : Nat}

theorem beginLoop (h : Passed c l v u s) :
    Cursor c l v u 0 (move .init s) ∧ At c .test (move .init s) := by
  have fr : Frame c l v u s := ⟨h.ready,h.kept,h.saved,h.image⟩
  have eq : Keep s (move .init s) ∧ (move .init s).regs.get .rcx = 1 ∧
      (move .init s).rip = s.rip + 5#64 := by
    simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_imm .d .rcx _ (show Live s from h.kept.live)]
    simp (config := {decide := true}) [Keep,bank,Regs.get_set_ne,Value.writeView]
  refine ⟨⟨fr.keep eq.1,by rw [eq.2.1]; rfl⟩,?_⟩
  rw [At,eq.2.2,h.pc,BitVec.add_assoc]
  rfl

theorem report (p : Permit c l v u) (h : Frame c l v u s) (pos : At c .reject s) :
    Frame c l v u (move .reject s) ∧ (move .reject s).rip = c.base + 1339#64 ∧
      (move .reject s).regs.get .rax = 18 := by
  change s.rip = c.base + 1421#64 at pos
  refine ⟨h.keep ?_,?_⟩
  all_goals
    simp only [move,code,execute,List.foldl_cons,List.foldl_nil]
    rw [step_mov_reg_imm .d .rax _ (show Live s from h.kept.live)]
    rw [step_jmp_rel _ (by exact h.kept.live) (by simp only [pos,BitVec.add_assoc];exact p.restore)]
    simp (config := {decide := true}) [Keep,bank,Regs.get_set_ne,Value.writeView,pos,BitVec.add_assoc]

#print axioms beginLoop
#print axioms report
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Ascending
