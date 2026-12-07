import Proofs.SHA512Block.ARM64SeedCompressionCall

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)

def FinalReplay (bytes : List (Array UInt8)) (base : Word) (s out : Arm64.State) : Prop :=
  ∃ (code : List Arm64.Instr) (events : List InstructionObservation),
    Replay (routineImage bytes base) s code events out ∧ code.all localInstruction = true

theorem FinalReplay.fragment {bytes : List (Array UInt8)} {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine (routineImage bytes) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (routineImage bytes base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) : FinalReplay bytes base s (runDecoded code s) := by
  obtain ⟨events, ran⟩ := fragment_replay checked pc loaded done
  exact ⟨code, events, ran, checkStraightLine_permitted checked⟩

theorem FinalReplay.keepCode {bytes : List (Array UInt8)} {base : Word} {s out : Arm64.State} (path : FinalReplay bytes base s out)
    (loaded : (routineImage bytes base).CodeLoaded s.mem) : (routineImage bytes base).CodeLoaded out.mem := by
  obtain ⟨_, _, ran, safe⟩ := path
  exact ran.keeps_code safe loaded

theorem FinalReplay.trans {bytes : List (Array UInt8)} {base : Word} {s mid out : Arm64.State}
    (left : FinalReplay bytes base s mid) (right : FinalReplay bytes base mid out) : FinalReplay bytes base s out := by
  obtain ⟨a, ae, ap, asafe⟩ := left
  obtain ⟨b, be, bp, bsafe⟩ := right
  exact ⟨a ++ b, ae ++ be, ap.append bp, by simp [asafe, bsafe]⟩

structure FinalCode (bytes : List (Array UInt8)) : Prop where
  test : checkStraightLine (routineImage bytes) 60 zeroTestCode = true
  zero : checkStraightLine (routineImage bytes) 68 zeroByteCode = true
  digest : checkStraightLine (routineImage bytes) 172 digestWordCode = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem FinalReplay.seedZeroPrefix_replays {bytes : List (Array UInt8)} (checks : FinalCode bytes) (base : Word) (s : Arm64.State) (pc : s.pc = base + 60#64)
    (loaded : (routineImage bytes base).CodeLoaded s.mem) (running : s.status = .Running)
    (first : s.readReg64 .x10 = 33#64)
    (write : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (n : Nat) (bound : n ≤ 95) : FinalReplay bytes base s (seedZeroPrefix s n) := by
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
    have testRun : FinalReplay bytes base mid tested :=
      FinalReplay.fragment checks.test (prior.pc.trans pc) (ran.keepCode loaded)
        (test.status.trans (prior.status.trans running))
    have bytePC : tested.pc = base + 68#64 := by
      rw [test.pc, if_neg (show i.val ≠ 128 by dsimp [i]; omega), prior.pc, pc, BitVec.add_assoc]
      rfl
    have wrote : FinalReplay bytes base tested (seedZeroPrefix s (n + 1)) :=
      FinalReplay.fragment checks.zero bytePC (testRun.keepCode (ran.keepCode loaded))
        (next.status.trans running)
    exact ran.trans (testRun.trans wrote)

set_option maxRecDepth 8192 in
theorem FinalReplay.zeroSeedBuffer_replays {bytes : List (Array UInt8)} (checks : FinalCode bytes) (base : Word) (s : Arm64.State) (pc : s.pc = base + 60#64)
    (loaded : (routineImage bytes base).CodeLoaded s.mem) (running : s.status = .Running)
    (first : s.readReg64 .x10 = 33#64)
    (write : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true) :
    FinalReplay bytes base s (zeroSeedBuffer s) ∧ (zeroSeedBuffer s).pc = base + 80#64 := by
  have loops := FinalReplay.seedZeroPrefix_replays checks base s pc loaded running first write 95 (by decide)
  have last := seedZeroPrefix_effect s first write 95 (by decide)
  have test := zeroTest_effect (seedZeroPrefix s 95) ⟨128, by decide⟩ last.cursor
  have exit := FinalReplay.fragment checks.test (last.pc.trans pc)
    (loops.keepCode loaded) (test.status.trans (last.status.trans running))
  refine ⟨loops.trans exit, ?_⟩
  rw [zeroSeedBuffer, test.pc, if_pos rfl, last.pc, pc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem FinalReplay.emitDigest_replays {bytes : List (Array UInt8)} (checks : FinalCode bytes) (base : Word) (s : Arm64.State) (pc : s.pc = base + 172#64)
    (loaded : (routineImage bytes base).CodeLoaded s.mem) (running : s.status = .Running)
    (ready : DigestOutputGrant s) (n : Nat) (bound : n ≤ 8) : FinalReplay bytes base s (emitDigest s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil s running, rfl⟩
  | succ n ih =>
    have ran := ih (by omega)
    have prior := emitDigest_effect s ready n (by omega)
    have next := emitDigest_effect s ready (n + 1) bound
    have whereNext : (emitDigest s n).pc = base + 172#64 := by
      rw [prior.pc, if_neg (by omega), BitVec.add_zero, pc]
    exact ran.trans (FinalReplay.fragment checks.digest whereNext (ran.keepCode loaded)
      (next.status.trans running))

end Crypto.SHA512Block.ARM64
