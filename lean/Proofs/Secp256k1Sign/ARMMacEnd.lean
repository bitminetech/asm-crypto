import Proofs.Secp256k1Sign.ARMMacCore
import Proofs.Secp256k1Sign.MacAccess

namespace Crypto.Secp256k1.Sign.ARM64
open Arm64
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.HMACSHA256.ARM64
open Crypto.Baseline (Authority)

attribute [local irreducible] EthLib.Cryptography.Hash.Hmac.hmac EthLib.Cryptography.Hash.Hmac.hmac32

open ECDH.ARM64 (Reads)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)

attribute [local irreducible] runDecoded decodedEvents

def macEnd (j : MacIndex) (o : Crypto.ARM64.CallFrame.State) := runDecoded (saveTag (replacesKey j)) o.cpu

def macEvents (os : SignImage.ARM64.System) (j : MacIndex) (s : State) (events : List Crypto.ARM64.Imported.InstructionObservation)
    (o : Crypto.ARM64.CallFrame.State) := (launchEvents os j s ++ events) ++ decodedEvents (saveTag (replacesKey j)) o.cpu

variable {fast os base auth fpcr j s c events o}

theorem MacCore.tag_access (h : MacCore fast os base auth fpcr j s c events o) :
    Reads o.cpu.mem (o.cpu.sp + 392#64) ∧
    WriteBlock o.cpu.mem (o.cpu.sp + if replacesKey j then 24#64 else 88#64) := by
  have rights := mac_preserves_grants h.serial
  rw [h.stack]
  constructor
  · intro i
    exact rights.read _ _ (mac_word_read h.child.upper (fun p hp => (h.child.read p hp).2) i)
  · have grant (i : Fin 4) := mac_word_write h.child.upper
      (fun p hp => (h.child.write p hp).2) (replacesKey j) i
    constructor <;> rw [rights.write]
    · simpa using grant 0
    · exact grant 1
    · exact grant 2
    · exact grant 3

theorem MacCore.finished (h : MacCore fast os base auth fpcr j s c events o) :
    MacFinished j base s (macEnd j o) c :=
  mac_finished h.front.setup h.front.called h.child.upper h.result h.pc h.stack h.output
    (save_tag_effect _ _ h.tag_access.1 h.tag_access.2)

theorem mac_events_public {other auth' t d ys v}
    (h : MacCore fast os base auth fpcr j s c events o)
    (g : MacCore fast os base auth' other j t d ys v)
    (same : s.sp = t.sp) (sizes : shape c = shape d) :
    macEvents os j s events o = macEvents os j t ys v := by
  have before := mac_core_public h g same sizes
  have trace := save_tag_public (replacesKey j) (h.pc.trans g.pc.symm)
    (h.stack.trans (same.trans g.stack.symm))
    h.tag_access.1 g.tag_access.1 h.tag_access.2 g.tag_access.2
  rw [macEvents,macEvents,before,trace]

end Crypto.Secp256k1.Sign.ARM64
