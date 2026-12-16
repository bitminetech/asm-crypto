import Proofs.KzgExtendedCells.ARMInvocation
import Proofs.KzgExtendedCells.ARMLayout
set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded InstructionObservation instructionObservation address_delta loaded_fetch_of_fetch)
open Crypto.ARM64.Linked (LinkedExecution replay_linked Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)

open Crypto.HMACSHA256.ARM64 (enteredState enter_code frameMem saveCode decodedEvents)
open Crypto.Poly1305.ARM64 (run_append call_state fragment_replay checkStraightLine_permitted decodeAt)
open Crypto.X25519.Mul.ARM64 (mov movz)


set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
theorem jump {base : Word} {s : State} {off : Nat} {op : Instr}
    (decoded : Crypto.Poly1305.ARM64.decodeAt image off = some op)
    (allowed : Crypto.ARM64.Linked.Operation op)
    (pc : s.pc = base + BitVec.ofNat 64 off)
    (fits : off < 2^64)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running)
    (nextLive : (execute op s).status = .Running) :
    LinkedExecution (imageAt base) s [instructionObservation op s] (execute op s) := by
  have offset : (s.pc - base).toNat = off := by
    rw [pc, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  have declared : (imageAt base .wrapper).fetch s.pc = some op := by
    change (((imageAt base .wrapper).readWordOff (s.pc - base).toNat).bind Arm64.decode) = _
    rw [offset]
    exact decoded
  exact .step (routine := .wrapper) allowed live declared (loaded_fetch_of_fetch loaded declared)
    (.nil _ nextLive)


open Crypto.Poly1305.ARM64 (checkStraightLine)
theorem straight {base : Word} {s : State} {site : Nat} {ops : List Instr}
    (checked : checkStraightLine image site ops = true)
    (pc : s.pc = base + BitVec.ofNat 64 site)
    (loaded : (imageAt base .wrapper).CodeLoaded s.mem)
    (live : (runDecoded ops s).status = .Running) :
    LinkedExecution (imageAt base) s (decodedEvents ops s) (runDecoded ops s) := by
  obtain ⟨events,path⟩ := fragment_replay checked pc loaded live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := imageAt base) (routine := Code.wrapper) path (checkStraightLine_permitted checked)

theorem enter_checked : checkStraightLine image 0 enterCode = true := by decide +kernel
theorem pad_checked : checkStraightLine image 48 padCode = true := by decide +kernel
theorem pad_decoded : decodeAt image 76 = some padBranch := by decide +kernel
theorem roots_checked : checkStraightLine image 80 prepareRoots = true := by decide +kernel
theorem roots_decoded : decodeAt image 92 = some rootsCall := by decide +kernel
theorem fft_checked : checkStraightLine image 96 prepareFft = true := by decide +kernel
theorem fft_decoded : decodeAt image 112 = some fftCall := by decide +kernel
theorem reversal_checked : checkStraightLine image 116 prepareReversal = true := by decide +kernel
theorem reversal_decoded : decodeAt image 128 = some reversalCall := by decide +kernel
theorem init_checked : checkStraightLine image 132 initEncode = true := by decide +kernel
theorem encode_checked : checkStraightLine image 136 prepareEncode = true := by decide +kernel
theorem encode_decoded : decodeAt image 144 = some encodeCall := by decide +kernel
theorem next_checked : checkStraightLine image 148 nextEncode = true := by decide +kernel
theorem next_decoded : decodeAt image 160 = some encodeBranch := by decide +kernel

end Crypto.Kzg.ExtendedCells.ARM64
