import Proofs.SHA512Block.ARM64FinalCodeReplay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)

private abbrev seedFinalBytes := Crypto.SHA512SeedImage.ARM64.final

abbrev FinalPath := FinalReplay seedFinalBytes

theorem FinalPath.fragment {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine seedFinalProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (seedFinalProgram base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) : FinalPath base s (runDecoded code s) :=
  FinalReplay.fragment checked pc loaded done

theorem FinalPath.keepCode {base : Word} {s out : Arm64.State} (path : FinalPath base s out)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) : (seedFinalProgram base).CodeLoaded out.mem :=
  FinalReplay.keepCode path loaded

theorem FinalPath.trans {base : Word} {s mid out : Arm64.State}
    (left : FinalPath base s mid) (right : FinalPath base mid out) : FinalPath base s out :=
  FinalReplay.trans left right

private theorem seedFinalChecks : FinalCode seedFinalBytes := by
  constructor <;> decide +kernel

theorem seedZeroPrefix_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 60#64)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) (running : s.status = .Running)
    (first : s.readReg64 .x10 = 33#64)
    (write : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true)
    (n : Nat) (bound : n ≤ 95) : FinalPath base s (seedZeroPrefix s n) :=
  FinalReplay.seedZeroPrefix_replays seedFinalChecks base s pc loaded running first write n bound

theorem zeroSeedBuffer_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 60#64)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) (running : s.status = .Running)
    (first : s.readReg64 .x10 = 33#64)
    (write : ∀ i, 33 ≤ i → i < 128 → s.mem.canWrite (s.readReg64 .x21 + BitVec.ofNat 64 i) 1 = true) :
    FinalPath base s (zeroSeedBuffer s) ∧ (zeroSeedBuffer s).pc = base + 80#64 :=
  FinalReplay.zeroSeedBuffer_replays seedFinalChecks base s pc loaded running first write

theorem emitDigest_replays (base : Word) (s : Arm64.State) (pc : s.pc = base + 172#64)
    (loaded : (seedFinalProgram base).CodeLoaded s.mem) (running : s.status = .Running)
    (ready : DigestOutputGrant s) (n : Nat) (bound : n ≤ 8) : FinalPath base s (emitDigest s n) :=
  FinalReplay.emitDigest_replays seedFinalChecks base s pc loaded running ready n bound

end Crypto.SHA512Block.ARM64
