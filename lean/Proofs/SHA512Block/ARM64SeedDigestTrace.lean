import Proofs.SHA512Block.ARM64FinalReplay
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.SHA512Block.ARM64

open Crypto.AES128CTR.ARM64 (PublicRegisters checkPublicFragment replay_public)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine fragment_replay)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.Reference.SHA512Block (Word)

def digestLoopCode : Nat → List Arm64.Instr
  | 0 => []
  | n + 1 => digestLoopCode n ++ digestWordCode

theorem digestLoopCode_local (n : Nat) : (digestLoopCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have valid : digestWordCode.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
    simp [digestLoopCode, ih, valid]

private theorem digestWord_public {image s t u v x y} (a : Replay image s digestWordCode x u)
    (b : Replay image t digestWordCode y v) (h : PublicRegisters [10#5, 19#5, 20#5] s t) : x = y :=
  (replay_public a b h (by intro impossible; contradiction) (by decide +kernel)).1

set_option maxRecDepth 8192 in
theorem digestLoop_tracePublic_at {bytes : List (Array UInt8)} {base : Word} {s t : Arm64.State}
    (check : checkStraightLine (routineImage bytes) 172 digestWordCode = true)
    (a : DigestOutputGrant s) (b : DigestOutputGrant t)
    (pcS : s.pc = base + 172#64) (pcT : t.pc = base + 172#64)
    (textS : (routineImage bytes base).CodeLoaded s.mem) (textT : (routineImage bytes base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) (dst : s.readReg64 .x20 = t.readReg64 .x20) :
    ∀ n ≤ 8, ∃ e, Replay (routineImage bytes base) s (digestLoopCode n) e (emitDigest s n) ∧
      Replay (routineImage bytes base) t (digestLoopCode n) e (emitDigest t n) := by
  intro n fit
  induction n with
  | zero => exact ⟨[], .nil _ aliveS, .nil _ aliveT⟩
  | succ n ih =>
    let u := emitDigest s n
    let v := emitDigest t n
    have left := emitDigest_effect s a n (by omega)
    have right := emitDigest_effect t b n (by omega)
    have nextS := emitDigest_effect s a (n + 1) fit
    have nextT := emitDigest_effect t b (n + 1) fit
    obtain ⟨before, first, second⟩ := ih (by omega)
    have locS : u.pc = base + 172#64 := by
      rw [show u.pc = _ from left.pc, if_neg (by omega), BitVec.add_zero, pcS]
    have locT : v.pc = base + 172#64 := by
      rw [show v.pc = _ from right.pc, if_neg (by omega), BitVec.add_zero, pcT]
    obtain ⟨tail, x⟩ := fragment_replay check locS (first.keeps_code (digestLoopCode_local n) textS)
      (nextS.status.trans aliveS)
    obtain ⟨_, y⟩ := fragment_replay check locT (second.keeps_code (digestLoopCode_local n) textT)
      (nextT.status.trans aliveT)
    have same : PublicRegisters [10#5, 19#5, 20#5] u v := by
      refine ⟨locS.trans locT.symm, left.stack.trans (sp.trans right.stack.symm), ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · exact left.index.trans right.index.symm
      · exact left.ctx.trans (src.trans right.ctx.symm)
      · exact left.dst.trans (dst.trans right.dst.symm)
    exact ⟨before ++ tail, first.append x, second.append ((digestWord_public x y same).symm ▸ y)⟩


theorem digestLoop_tracePublic {base : Word} {s t : Arm64.State} (a : DigestOutputGrant s) (b : DigestOutputGrant t)
    (pcS : s.pc = base + 172#64) (pcT : t.pc = base + 172#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (aliveS : s.status = .Running) (aliveT : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x19 = t.readReg64 .x19) (dst : s.readReg64 .x20 = t.readReg64 .x20) :
    ∀ n ≤ 8, ∃ e, Replay (seedFinalProgram base) s (digestLoopCode n) e (emitDigest s n) ∧
      Replay (seedFinalProgram base) t (digestLoopCode n) e (emitDigest t n) :=
  digestLoop_tracePublic_at (bytes := Crypto.SHA512SeedImage.ARM64.final) (by decide +kernel)
    a b pcS pcT textS textT aliveS aliveT sp src dst

end Crypto.SHA512Block.ARM64
