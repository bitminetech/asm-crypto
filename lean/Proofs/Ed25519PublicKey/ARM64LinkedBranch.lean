import Proofs.Poly1305.ARM64Replay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta loaded_fetch_of_fetch instructionObservation)
open Crypto.Poly1305.ARM64 (Replay decodeAt routineImage)

def linkedBranch (s : Arm64.State) (delta : BitVec 64) := runDecoded [.bl delta] s

structure LinkedBranchView (s out : Arm64.State) (delta : BitVec 64) : Prop where
  target : out.pc = s.pc + delta
  link : out.readReg64 .lr = s.pc + 4#64
  status : out.status = s.status
  memory : out.mem = s.mem

theorem linkedBranch_effect (s : Arm64.State) (delta : BitVec 64) : LinkedBranchView s (linkedBranch s delta) delta := by
  constructor <;> simp (config := {decide := true}) [linkedBranch, runDecoded, Arm64.execInstWithSvc,
    Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

def BranchPath (image : BitVec 64 → Arm64.Program) (base : BitVec 64) (s : Arm64.State) (delta : BitVec 64) : Prop :=
  Replay (image base) s [.bl delta] [instructionObservation (.bl delta) s] (linkedBranch s delta)

theorem linkedBranch_replays (bytes : List (Array UInt8)) (base : BitVec 64) (s : Arm64.State)
    (offset : Nat) (delta : BitVec 64) (fits : offset < 2^64)
    (decoded : decodeAt (routineImage bytes) offset = some (.bl delta)) (pc : s.pc = base + BitVec.ofNat 64 offset)
    (text : (routineImage bytes base).CodeLoaded s.mem) (awake : s.status = .Running) : BranchPath (routineImage bytes) base s delta := by
  have here : (s.pc - base).toNat = offset := by rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have fetched : (routineImage bytes base).fetch s.pc = some (.bl delta) := by
    change ((routineImage bytes base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [here]
    exact decoded
  exact .step awake fetched (loaded_fetch_of_fetch text fetched) (.nil _ ((linkedBranch_effect s delta).status.trans awake))

end Crypto.Ed25519.PublicKey.ARM64
