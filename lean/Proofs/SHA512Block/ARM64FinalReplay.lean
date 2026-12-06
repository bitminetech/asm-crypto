import Proofs.SHA512Block.ARM64SeedCompressionCall

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)

def FinalPath (base : Word) (s out : Arm64.State) : Prop :=
  ∃ (code : List Arm64.Instr) (events : List InstructionObservation),
    Replay (seedFinalProgram base) s code events out ∧ code.all localInstruction = true

theorem FinalPath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine seedFinalProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (seedFinalProgram base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) : FinalPath base s (runDecoded code s) := by
  obtain ⟨events, ran⟩ := fragment_replay checked pc loaded done
  exact ⟨code, events, ran, checkStraightLine_permitted checked⟩

theorem FinalPath.keepCode {base : Word} {s out : Arm64.State} (path : FinalPath base s out)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) : (seedFinalProgram base).CodeLoaded out.mem := by
  obtain ⟨_, _, ran, safe⟩ := path
  exact ran.keeps_code safe loaded

theorem FinalPath.trans {base : Word} {s mid out : Arm64.State}
    (left : FinalPath base s mid) (right : FinalPath base mid out) : FinalPath base s out := by
  obtain ⟨a, ae, ap, asafe⟩ := left
  obtain ⟨b, be, bp, bsafe⟩ := right
  exact ⟨a ++ b, ae ++ be, ap.append bp, by simp [asafe, bsafe]⟩

private theorem finalZeroTest_checked : checkStraightLine seedFinalProgram 60 zeroTestCode = true := by decide +kernel
private theorem finalZeroByte_checked : checkStraightLine seedFinalProgram 68 zeroByteCode = true := by decide +kernel
private theorem finalDigestWord_checked : checkStraightLine seedFinalProgram 172 digestWordCode = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedZeroPrefix_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 60#64)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) (running : s.status = .Running)
    (first : s.readReg64 .x10 = 33#64)
    (write : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (n : Nat) (bound : n ≤ 95) : FinalPath base s (seedZeroPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    let mid := seedZeroPrefix s n
    let i : Fin 129 := ⟨33 + n, by omega⟩
    let tested := runDecoded zeroTestCode mid
    have ran := ih (by omega)
    have prior := seedZeroPrefix_effect s first write n (by omega)
    have next := seedZeroPrefix_effect s first write (n + 1) bound
    have test := zeroTest_effect mid i prior.cursor
    have testRun : FinalPath base mid tested :=
      FinalPath.fragment finalZeroTest_checked (prior.pc.trans pc) (ran.keepCode loaded)
        (test.status.trans (prior.status.trans running))
    have bytePC : tested.pc = base + 68#64 := by
      rw [test.pc, if_neg (show i.val ≠ 128 by dsimp [i]; omega), prior.pc, pc, BitVec.add_assoc]
      rfl
    have wrote : FinalPath base tested (seedZeroPrefix s (n + 1)) :=
      FinalPath.fragment finalZeroByte_checked bytePC (testRun.keepCode (ran.keepCode loaded))
        (next.status.trans running)
    exact ran.trans (testRun.trans wrote)

set_option maxRecDepth 8192 in
theorem zeroSeedBuffer_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 60#64)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) (running : s.status = .Running)
    (first : s.readReg64 .x10 = 33#64)
    (write : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true) :
    FinalPath base s (zeroSeedBuffer s) ∧ (zeroSeedBuffer s).pc = base + 80#64 := by
  have loops := seedZeroPrefix_replays base s pc loaded running first write 95 (by decide)
  have last := seedZeroPrefix_effect s first write 95 (by decide)
  have test := zeroTest_effect (seedZeroPrefix s 95) ⟨128, by decide⟩ last.cursor
  have exit := FinalPath.fragment finalZeroTest_checked (last.pc.trans pc)
    (loops.keepCode loaded) (test.status.trans (last.status.trans running))
  refine ⟨loops.trans exit, ?_⟩
  rw [zeroSeedBuffer, test.pc, if_pos rfl, last.pc, pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem emitDigest_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 172#64)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) (running : s.status = .Running)
    (ready : DigestOutputGrant s) (n : Nat) (bound : n ≤ 8) : FinalPath base s (emitDigest s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    have ran := ih (by omega)
    have prior := emitDigest_effect s ready n (by omega)
    have next := emitDigest_effect s ready (n + 1) bound
    have whereNext : (emitDigest s n).pc = base + 172#64 := by
      rw [prior.pc, if_neg (by omega), BitVec.add_zero, pc]
    exact ran.trans (FinalPath.fragment finalDigestWord_checked whereNext (ran.keepCode loaded)
      (next.status.trans running))

end Crypto.SHA512Block.ARM64
