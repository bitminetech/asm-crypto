import Proofs.SHA512Block.ARM64BlockReplay
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.SHA512Block.ARM64

open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine)
open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public needsFlags)
open Crypto.Reference.SHA512Block (Word)

def feedCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => feedCode n ++ feedPair n

theorem feedCode_local (n : Nat) (fit : n ≤ 4) :
    (feedCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have forms : ∀ j : Fin 4, (feedPair j.val).all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    have safe : (feedPair n).all Crypto.Poly1305.ARM64.localInstruction = true := forms ⟨n, by omega⟩
    simp [feedCode, safe, ih (by omega)]

set_option maxRecDepth 8192 in
private theorem feedPair_public {image : Arm64.Program} {s t u v : Arm64.State}
    {x y : List Crypto.ARM64.Imported.InstructionObservation} (i : Fin 4)
    (a : Replay image s (feedPair i.val) x u) (b : Replay image t (feedPair i.val) y v)
    (same : PublicRegisters [0#5] s t) : x = y := by
  have controls : ∀ j : Fin 4, checkPublicFragment [0#5] (feedPair j.val) = true := by decide +kernel
  have flags : needsFlags (feedPair i.val) = false := rfl
  exact (replay_public a b same (by intro impossible; rw [flags] at impossible; contradiction) (controls i)).1

set_option maxRecDepth 8192 in
theorem feedRun_tracePublic {base : Word} {s t : Arm64.State} (a : FeedAccess s) (b : FeedAccess t)
    (pcS : s.pc = base + 844#64) (pcT : t.pc = base + 844#64)
    (textS : (blockProgram base).CodeLoaded s.mem) (textT : (blockProgram base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running) (sp : s.sp = t.sp)
    (ptr : hashAddress s = hashAddress t) :
    ∀ n ≤ 4, ∃ e, Replay (blockProgram base) s (feedCode n) e (feedRun s n) ∧
      Replay (blockProgram base) t (feedCode n) e (feedRun t n) := by
  intro n bound
  induction n with
  | zero => exact ⟨[], .nil _ aliveS, .nil _ aliveT⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    let u := feedRun s n
    let v := feedRun t n
    have p := feedRun_effect s a n (by omega)
    have q := feedRun_effect t b n (by omega)
    have afterS := feedRun_effect s a (n + 1) bound
    have afterT := feedRun_effect t b (n + 1) bound
    obtain ⟨before, x, y⟩ := ih (by omega)
    have hereS : u.pc = base + BitVec.ofNat 64 (844 + 16 * n) := by
      rw [show u.pc = _ from p.pc, pcS, BitVec.ofNat_add, BitVec.add_assoc]
    have hereT : v.pc = base + BitVec.ofNat 64 (844 + 16 * n) := by
      rw [show v.pc = _ from q.pc, pcT, BitVec.ofNat_add, BitVec.add_assoc]
    have checks : ∀ j : Fin 4, checkStraightLine blockProgram (844 + 16 * j.val) (feedPair j.val) = true := by
      decide +kernel
    obtain ⟨tail, nextS⟩ := fragment_replay (checks i) hereS (x.keeps_code (feedCode_local n (by omega)) textS)
      (afterS.status.trans aliveS)
    obtain ⟨_, nextT⟩ := fragment_replay (checks i) hereT (y.keeps_code (feedCode_local n (by omega)) textT)
      (afterT.status.trans aliveT)
    have inputs : PublicRegisters [0#5] u v := by
      refine ⟨hereS.trans hereT.symm, p.stack.trans (sp.trans q.stack.symm), ?_⟩
      intro reg member
      simp only [List.mem_singleton] at member
      subst reg
      exact p.hashPtr.trans (ptr.trans q.hashPtr.symm)
    have same := feedPair_public i nextS nextT inputs
    exact ⟨before ++ tail, x.append nextS, y.append (same.symm ▸ nextT)⟩

end Crypto.SHA512Block.ARM64
