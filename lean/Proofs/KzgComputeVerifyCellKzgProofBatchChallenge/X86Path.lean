import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Walk
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Wrapper
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Baseline (Authority)

def Located (base : BitVec 64) (block : Block) (s : Cpu) :=
  s.rip = base + BitVec.ofNat 64 block.offset

abbrev Path (base : BitVec 64) := Walk (Located base) Block.eval

variable {s u : Cpu} {xs : List (Block × Cpu)} {base : BitVec 64}

theorem path_replay (path : Path base s xs u)
    {a : Authority} (rights : CodeAuthority x86Instructions base a)
    (available : ∀ b t, (b,t) ∈ xs → loaded x86Instructions base t ∧
      Grants a b.code t ∧ (b.eval t).ms = none) :
    ReplayAt base a s (Walk.trace Block.trace xs) u := by
  refine path.compose Block.trace (ReplayAt base a) (.nil _) ?_ (fun a b => a.append b)
  intro b t seen pos
  obtain ⟨code,data,live⟩ := available b t seen
  exact b.replay pos code rights data live

theorem LengthRoute.walk (path : LengthRoute base s u) (pc : s.rip = base + 74#64) :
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
    ∃ xs, Path s.rip s xs u ∧ xs.length ≤ 4 ∧
      ∀ pair ∈ xs, pair.1 = .entry ∨ pair.1 = .lengthA ∨ pair.1 = .lengthB ∨ pair.1 = .lengthC := by
  have init : Path s.rip s [(.entry,s)] (afterGuard s) :=
    Walk.one (b := Block.entry) (by change s.rip = s.rip + 0#64; simp)
  have rest {w : Cpu} (pc : (afterGuard s).rip = s.rip + 74#64)
      (route : LengthRoute s.rip (afterGuard s) w) :
      ∃ xs, Path s.rip s xs w ∧ xs.length ≤ 4 ∧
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
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
