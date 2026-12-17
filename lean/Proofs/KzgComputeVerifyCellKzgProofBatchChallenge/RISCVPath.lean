import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Walk
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVWrapper
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.RISCV64.Linked (Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants)

def Located (base : BitVec 64) (block : Block) (s : CPU) :=
  s.pc = base + BitVec.ofNat 64 block.offset

abbrev Path (base : BitVec 64) := Walk (Located base) Block.eval

variable {s u : CPU} {xs : List (Block × CPU)} {base : BitVec 64}

theorem path_replay (path : Path base s xs u)
    (available : ∀ b t, (b,t) ∈ xs → Loaded (images base) t.mem ∧
      CodeGrants riscvInstructions base t ∧ DataGrants b.code t) :
    ReplayAt base s (Walk.trace Block.trace xs) u := by
  refine path.compose Block.trace (ReplayAt base) (.nil _) ?_ (fun a b => a.append b)
  intro b t seen pos
  obtain ⟨code,exec,data⟩ := available b t seen
  exact b.replay pos code exec data

theorem LengthRoute.walk (path : LengthRoute base s u) (pc : s.pc = base + 72#64) :
    ∃ xs, Path base s xs u ∧ xs.length ≤ 3 ∧
      ∀ pair ∈ xs, pair.1 = .lengthA ∨ pair.1 = .lengthB ∨ pair.1 = .lengthC := by
  have a : Path base s [(.lengthA,s)] (firstSize s) := by
    rw [firstSize_eq]
    exact Walk.one (b := Block.lengthA) pc
  cases path with
  | first _ =>
    exact ⟨_,a,by simp,by simp⟩
  | second pass _ =>
    have b : Path base (firstSize s) [(.lengthB,firstSize s)] (testB (firstSize s)) :=
      Walk.one (b := Block.lengthB) pass
    exact ⟨_,a.append b,by simp,by simp⟩
  | third pass again =>
    have b : Path base (firstSize s) [(.lengthB,firstSize s)] (testB (firstSize s)) :=
      Walk.one (b := Block.lengthB) pass
    have c : Path base (testB (firstSize s)) [(.lengthC,testB (firstSize s))]
        (testC (testB (firstSize s))) := Walk.one (b := Block.lengthC) again
    exact ⟨_,(a.append b).append c,by simp,by simp⟩

theorem Screen.walk {b : Buffers} {q : Request} (path : Screen b q s u) :
    ∃ xs, Path s.pc s xs u ∧ xs.length ≤ 4 ∧
      ∀ pair ∈ xs, pair.1 = .entry ∨ pair.1 = .lengthA ∨ pair.1 = .lengthB ∨ pair.1 = .lengthC := by
  have init : Path s.pc s [(.entry,s)] (afterGuard s) :=
    Walk.one (b := Block.entry) (by change s.pc = s.pc + 0#64; simp)
  have rest {w : CPU} (pc : (afterGuard s).pc = s.pc + 72#64)
      (route : LengthRoute s.pc (afterGuard s) w) :
      ∃ xs, Path s.pc s xs w ∧ xs.length ≤ 4 ∧
        ∀ pair ∈ xs, pair.1 = .entry ∨ pair.1 = .lengthA ∨ pair.1 = .lengthB ∨ pair.1 = .lengthC := by
    obtain ⟨ys,steps,bound,kind⟩ := route.walk pc
    refine ⟨_,init.append steps,by simp;omega,?_⟩
    intro pair hit
    simp only [List.singleton_append,List.mem_cons] at hit
    rcases hit with rfl|hit
    · exact .inl rfl
    · exact .inr (kind _ hit)
  cases path with
  | small _ _ _ => exact ⟨_,init,by simp,by simp⟩
  | mismatch _ _ pc route _ _ _ => exact rest pc route
  | ready _ pc route _ _ _ => exact rest pc route

#print axioms path_replay
#print axioms Screen.walk
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
