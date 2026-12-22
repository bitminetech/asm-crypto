import Proofs.Secp256k1Sign.X86MacCore
import Proofs.Secp256k1Sign.MacAccess

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open ECDH.X86_64 (parentTrace DataGrants)
open Crypto.ChaCha20.X86_64 renaming execute → runOps

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.HMACSHA256.X86_64
open Crypto.X86_64 (byteView)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32


attribute [local irreducible] runOps parentTrace

def macEnd (j : MacIndex) (o : Cpu) := runOps (saveTag (replacesKey j)) o

def macEvents (os : SignImage.X86_64.System) (j : MacIndex) (s : Cpu) (events : List Crypto.X86_64.Event)
    (o : Cpu) := (launchEvents os j s ++ events) ++ parentTrace (saveTag (replacesKey j)) o

variable {fast os base auth j s c events o}

theorem MacCore.tag_access (h : MacCore fast os base auth j s c events o) :
    Allowed auth false (o.regs.get .rsp + 392#64) ∧
    Allowed auth true (o.regs.get .rsp + if replacesKey j then 24#64 else 88#64) := by
  rw [h.stack]
  have valid (off : Nat) (bound : off ≤ 392) (write : Bool) :
      Allowed auth write (s.regs.get .rsp + BitVec.ofNat 64 off) := by
    intro i p hp
    obtain ⟨b,hb,rfl⟩ := hp
    obtain ⟨read,store,canonical⟩ := h.child.range _ (mac_word_cell h.child.upper bound i b hb)
    exact ⟨canonical,by cases write <;> assumption⟩
  refine ⟨valid 392 (by decide) false,?_⟩
  cases replacesKey j
  · exact valid 88 (by decide) true
  · exact valid 24 (by decide) true

theorem MacCore.finished (h : MacCore fast os base auth j s c events o) :
    MacFinished j base s (macEnd j o) c :=
  mac_finished h.front.setup h.front.called h.child.upper h.result h.pc h.stack h.output
    (save_tag_effect _ _ h.result.live)

theorem mac_events_public {auth' t d ys v}
    (h : MacCore fast os base auth j s c events o)
    (g : MacCore fast os base auth' j t d ys v)
    (same : s.regs.get .rsp = t.regs.get .rsp) (sizes : shape c = shape d) :
    macEvents os j s events o = macEvents os j t ys v := by
  have before := mac_core_public h g same sizes
  have trace := save_tag_public (replacesKey j) (h.pc.trans g.pc.symm)
    (h.stack.trans (same.trans g.stack.symm)) h.result.live g.result.live
  rw [macEvents,macEvents,before,trace]

end Crypto.Secp256k1.Sign.X86_64
