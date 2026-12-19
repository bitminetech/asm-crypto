import Proofs.Secp256k1Sign.ARMMacKeep
import Proofs.Secp256k1Sign.ARMStableCode
import Proofs.Secp256k1Sign.MacStable

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.HMACSHA256
open Crypto.HMACSHA256.ARM64
open Crypto.Reference
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.CallFrame
open KeyProfile (armKey)
open FinishProfile (armFinish)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

structure MacImages (fast : Bool) (os : KeyProfile.System) (base sp : BitVec 64) (s : Arm64.State) (authority : Authority) : Prop where
  entryValid : (profileEntryText base).Valid
  keyTextValid : (profileEntryKeyText fast os base).Valid
  finishTextValid : (profileEntryFinishText fast os base).Valid
  shaTextValid : (profileEntrySHAText fast os base).Valid
  shaRead : ∀ p, (profileEntrySHAText fast os base).Contains p → authority.readable p ∧ s.mem.canRead p 1 = true
  codeExecute : ∀ p, profileEntryLinked fast os base p → authority.executable p
  loaded : (programAt entry (routineAddress base entry)).CodeLoaded s.mem
  keyLoaded : (programAt (armKey os fast) (routineAddress base Crypto.HMACSHA256.ARM64.key)).CodeLoaded s.mem
  finishLoaded : (programAt (armFinish os fast) (routineAddress base Crypto.HMACSHA256.ARM64.finish)).CodeLoaded s.mem
  shaLoaded : (finishSHAProgram fast (profileEntrySHA fast os base)).CodeLoaded s.mem
  away : ∀ p, (work sp 928).Contains p → ¬ profileEntryLinked fast os base p
  rights : ∀ p, MacCell sp p → authority.readable p ∧ authority.writable p
  entryClear : CodeClear sp 928 (programAt entry (routineAddress base entry))
  keyClear : CodeClear sp 928 (programAt (armKey os fast) (routineAddress base Crypto.HMACSHA256.ARM64.key))
  finishClear : CodeClear sp 928 (programAt (armFinish os fast) (routineAddress base Crypto.HMACSHA256.ARM64.finish))
  shaClear : CodeClear sp 928 (finishSHAProgram fast (profileEntrySHA fast os base))

theorem MacImages.transfer {fast os base sp s auth t} (h : MacImages fast os base sp s auth)
    (same : Stable s.mem t.mem sp 928) :
    MacImages fast os base sp t auth := by
  refine { h with
    shaRead := ?_
    loaded := stable_code same h.entryClear h.loaded
    keyLoaded := stable_code same h.keyClear h.keyLoaded
    finishLoaded := stable_code same h.finishClear h.finishLoaded
    shaLoaded := stable_code same h.shaClear h.shaLoaded }
  intro p hp
  have away : (work sp 928).Disjoint (profileEntrySHAText fast os base) :=
    fun q hit => h.away q hit.1 (.inr (.inr (.inr hit.2)))
  rw [same.read away p hp]
  exact h.shaRead p hp

end Crypto.Secp256k1.Sign.ARM64
