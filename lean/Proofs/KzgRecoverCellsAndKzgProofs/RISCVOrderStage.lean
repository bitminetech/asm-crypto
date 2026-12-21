import Proofs.KzgRecoverCellsAndKzgProofs.RISCVOrderFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed Path Retained Passed Preserved)
open Crypto.Kzg.RecoverCellsAndKzgProofs.Ascending

open Crypto.RISCV64 (Instruction)
open Crypto.Poly1305.RISCV64 (Op)
open Crypto.BlsXmd.RISCV64 (li ins lift)

def move (b : Block) (s : CPU) := execute (code b) s
def blockLog (b : Block) (s : CPU) := observations (code b) s

def At (c : Context) (b : Block) (s : CPU) :=
  s.pc = c.base + BitVec.ofNat 64 (offset b)

structure Permit (c : Context) (l : Layout) (v : Input) (u : CPU) : Prop where
  entry : Entry l v u
  start : ∀ s, Passed c l v u s → Grants c .init s
  test : ∀ i s, Cursor c l v u i s → At c .test s → i < v.indices.length → Grants c .test s
  read : ∀ i s, Cursor c l v u i s → At c .compare s → i+1 < v.indices.length → Grants c .compare s
  back : ∀ i s, Cursor c l v u i s → At c .back s → i+1 < v.indices.length → Grants c .back s
  errorCode : ∀ s, Frame c l v u s → At c .reject s → Grants c .reject s

variable {c : Context} {l : Layout} {v : Input} {u w s t : CPU} {i : Nat}

theorem beginLoop (h : Passed c l v u s) :
    Cursor c l v u 0 (move .init s) ∧ At c .test (move .init s) := by
  have fr : Frame c l v u s := ⟨h.ready,h.kept,h.saved,h.image⟩
  have eq : Keep s (move .init s) ∧ (move .init s).reg 5 = 1 ∧
      (move .init s).pc = s.pc + 2#64 := by
    simp (config := {decide := true}) [Keep,bank,move,code,execute,li,ins,lift,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,CPU.reg,CPU.put,CPU.advance]
  refine ⟨⟨fr.keep eq.1,by rw [eq.2.1]; rfl⟩,?_⟩
  rw [At,eq.2.2,h.pc,BitVec.add_assoc]
  rfl

theorem report (h : Frame c l v u s) (pos : At c .reject s) :
    Frame c l v u (move .reject s) ∧ (move .reject s).pc = c.base + 1104#64 ∧
      (move .reject s).reg 10 = 18 := by
  change s.pc = c.base + 1234#64 at pos
  refine ⟨h.keep ?_,?_⟩
  all_goals
    simp (config := {decide := true}) [Keep,bank,move,code,execute,li,ins,lift,
      Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Instruction.step,CPU.reg,CPU.put,CPU.advance,pos,BitVec.add_assoc]

#print axioms beginLoop
#print axioms report
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Ascending
