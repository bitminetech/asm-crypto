import Proofs.Secp256k1Sign.RISCVMacCore
import Proofs.Secp256k1Sign.MacAccess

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

def macEnd (j : MacIndex) (o : CPU) := runOps (saveTag (replacesKey j)) o

def macEvents (j : MacIndex) (s : CPU) (events : List (List Crypto.RISCV64.Access))
    (o : CPU) := (launchEvents j s ++ events) ++ observations (saveTag (replacesKey j)) o

variable {base j s c events o}

theorem MacCore.tag_access (h : MacCore base j s c events o) :
    Readable o.mem (o.reg 2 + 392#64) ∧ StoreAccess o (if replacesKey j then 24#64 else 88#64) := by
  unfold StoreAccess
  rw [h.stack]
  constructor
  · intro i
    apply Bool.and_eq_true_iff.mpr
    exact ⟨beq_iff_eq.mpr (mac_word_align (off := 392)
      h.child.align (by decide) i),
      (h.serial.permissions _ _).2 (mac_word_read h.child.upper h.child.read i)⟩
  · intro i
    apply Bool.and_eq_true_iff.mpr
    refine ⟨beq_iff_eq.mpr ?_,?_⟩
    · cases replacesKey j
      · exact mac_word_align (off := 88) h.child.align (by decide) i
      · exact mac_word_align (off := 24) h.child.align (by decide) i
    · rw [(h.serial.permissions _ _).1]
      exact mac_word_write h.child.upper h.child.write _ i

theorem MacCore.finished (h : MacCore base j s c events o) :
    MacFinished j base s (macEnd j o) c :=
  mac_finished h.front.setup h.front.called h.child.upper h.result h.pc h.stack h.output
    (save_tag_effect _ _)

theorem mac_events_public {t d ys v}
    (h : MacCore base j s c events o)
    (g : MacCore base j t d ys v)
    (same : s.reg 2 = t.reg 2) (sizes : shape c = shape d) :
    macEvents j s events o = macEvents j t ys v := by
  have before := mac_core_public h g same sizes
  have trace := save_tag_public (replacesKey j) (h.pc.trans g.pc.symm)
    (h.stack.trans (same.trans g.stack.symm))
  rw [macEvents,macEvents,before,trace]

end Crypto.Secp256k1.Sign.RISCV64
