import Proofs.Secp256k1Sign.ARMDrawPath
import Proofs.Secp256k1Sign.ARMMacImages

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.ARM64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue

structure SignerContext (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (a : Authority) (s : State) : Prop where
  scalar : ScalarContext os base (s.sp) (s.readReg64 .x26) s
  mac : MacImages fast (macSystem os) (base + destination os .mac) (s.sp) s a

variable {fast os base a j} {s t : State}

theorem SignerContext.transfer (h : SignerContext fast os base a s)
    (scalar : ScalarContext os base (t.sp) (t.readReg64 .x26) t) (stack : t.sp = s.sp)
    (same : Stable s.mem t.mem (s.sp) 928) :
    SignerContext fast os base a t := by
  refine ⟨scalar,?_⟩
  rw [stack]
  exact h.mac.transfer same

theorem SignerContext.writes (h : SignerContext fast os base a s) : MacWrites s := by
  have w := h.scalar.point.mul.window
  have sep := (w.permit (w.toSpace.slot 120 1 (by decide))).2
  have len := (w.permit (w.toSpace.slot 80 8 (by decide))).2
  have cap := (w.permit (w.toSpace.slot 192 8 (by decide))).2
  constructor
  · unfold Arm64.State.spAligned
    simp only [beq_iff_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and,show (15#64).toNat = 2^4-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
    exact w.toSpace.aligned
  · simpa only [BitVec.add_zero] using Crypto.ARM64.Imported.caller_region_write _ _ sep.valid sep.write 0 1 (Nat.le_refl 1)
  · simpa only [BitVec.add_zero] using Crypto.ARM64.Imported.caller_region_write _ _ len.valid len.write 0 8 (Nat.le_refl 8)
  · simpa only [BitVec.add_zero] using Crypto.ARM64.Imported.caller_region_write _ _ cap.valid cap.write 0 8 (Nat.le_refl 8)

theorem SignerContext.launch (h : SignerContext fast os base a s)
    (live : s.status = .Running) (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j)) :
    LaunchAccess os base j s := by
  exact ⟨pc,h.writes,h.scalar.point.code,live⟩

theorem SignerContext.entry_stable (h : SignerContext fast os base a s) (front : LaunchAccess os base j s) :
    Stable s.mem (macEntry os j s).mem (s.sp) 928 := by
  rw [front.called.memory,front.setup.memory]
  exact stable_header h.scalar.data.shape.space _ _ _

theorem SignerContext.clear (h : SignerContext fast os base a s) :
    MacClear (s.sp) base (program os base ()).code.length := by
  have clear : ClearRange (s.sp) 928 base (program os base ()).code.length :=
    h.scalar.point.parentClear
  exact clear.mac h.scalar.data.shape.space (by decide)

end Crypto.Secp256k1.Sign.ARM64
