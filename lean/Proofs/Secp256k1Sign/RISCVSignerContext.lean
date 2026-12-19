import Proofs.Secp256k1Sign.RISCVDrawPath
import Proofs.Secp256k1Sign.RISCVMacImages

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.P256.ModAdd (Words)
open Crypto.Baseline (Authority)
open Crypto.HMACSHA256.RISCV64
open EthLib.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 26000
set_option maxHeartbeats 4200000
attribute [local irreducible] macEntry scheduled launchEvents nonceValue

structure SignerContext (base : BitVec 64) (s : CPU) : Prop where
  scalar : ScalarContext base (s.reg 2) (s.reg 25) s
  mac : MacImages (base + destination .mac) (s.reg 2) s
  table : (orderPool base).base.toNat % 8 = 0

variable {base j} {s t : CPU}

theorem SignerContext.transfer (h : SignerContext base s)
    (scalar : ScalarContext base (t.reg 2) (t.reg 25) t) (stack : t.reg 2 = s.reg 2)
    (same : Stable s.mem t.mem (s.reg 2) 992) :
    SignerContext base t := by
  refine ⟨scalar,?_,h.table⟩
  rw [stack]
  exact h.mac.transfer same

theorem SignerContext.writes (h : SignerContext base s) : MacWrites s := by
  have w := h.scalar.point.mul.window
  have sep := (w.permit (w.toSpace.slot 120 1 (by decide))).2
  have len := (w.permit (w.toSpace.slot 80 8 (by decide))).2
  have cap := (w.permit (w.toSpace.slot 192 8 (by decide))).2
  constructor
  · have right := Crypto.ARM64.Imported.caller_region_write _ _ sep.valid sep.write 0 1 (Nat.le_refl 1)
    simpa [Crypto.RISCV64.Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,slotAt] using right
  · simpa only [BitVec.add_zero] using PointAdd.RISCV64.write64_granted _ _ len
      (w.toSpace.slot_align _ _ (by decide)) 0 (by decide) (Nat.le_refl 8)
  · simpa only [BitVec.add_zero] using PointAdd.RISCV64.write64_granted _ _ cap
      (w.toSpace.slot_align _ _ (by decide)) 0 (by decide) (Nat.le_refl 8)

theorem SignerContext.launch (h : SignerContext base s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset j)) :
    LaunchAccess base j s := by
  exact ⟨pc,h.writes,h.scalar.point.code,h.scalar.point.exec⟩

theorem SignerContext.entry_stable (h : SignerContext base s) (front : LaunchAccess base j s) :
    Stable s.mem (macEntry j s).mem (s.reg 2) 992 := by
  rw [front.called.memory,front.setup.memory]
  exact stable_header h.scalar.data.shape.space _ _ _

theorem SignerContext.clear (h : SignerContext base s) :
    MacClear (s.reg 2) base (Crypto.Keccak256.byteLength SignImage.RISCV64.instructions) := by
  have clear : ClearRange (s.reg 2) 992 base (Crypto.Keccak256.byteLength SignImage.RISCV64.instructions) :=
    h.scalar.point.parentClear ()
  exact clear.mac h.scalar.data.shape.space (by decide)

end Crypto.Secp256k1.Sign.RISCV64
