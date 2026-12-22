import Proofs.Secp256k1Sign.RISCVMacPath
import Proofs.Secp256k1Sign.MacRight

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000


attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32


attribute [local irreducible] runOps observations

variable {base j s c events t}

theorem MacPath.retain (h : MacPath base j s c events t)
    (hi : (s.reg 2).toNat + 1000 ≤ 2^64)
    {d e : Nat} (frame : SigningFrame s.mem (s.reg 2) d e) :
    SigningFrame t.mem (t.reg 2) d e := by
  rw [h.result.stack]
  exact h.result.effect.signing hi frame

theorem MacPath.step (h : MacPath base j s c events t) {a}
    (before : SlotsAt s.mem (s.reg 2) a) :
    SlotsAt t.mem (t.reg 2) a := by
  rw [h.result.stack]
  exact h.result.effect.slots before

theorem MacPath.grants (h : MacPath base j s c events t) :
    Crypto.HMACSHA256.ARM64.GrantsPreserved s.mem t.mem := by
  cases h with
  | @run xs o core _ _ =>
    have front : Crypto.HMACSHA256.ARM64.GrantsPreserved s.mem (macEntry j s).mem := by
      rw [core.front.called.memory,core.front.setup.memory]
      exact prepare_rights _ _ _ _ _
    have middle : Crypto.HMACSHA256.ARM64.GrantsPreserved (macEntry j s).mem o.mem := by
      exact ⟨fun p n => (core.serial.permissions p n).1,fun p n => (core.serial.permissions p n).2⟩
    have last : TagSaved (replacesKey j) o (macEnd j o) :=
      save_tag_effect _ _
    rw [last.memory]
    exact (front.trans middle).trans (tag_rights _ _ _)

end Crypto.Secp256k1.Sign.RISCV64
