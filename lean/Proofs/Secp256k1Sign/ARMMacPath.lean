import Proofs.Secp256k1Sign.ARMMacEnd
import Proofs.Secp256k1Sign.MacText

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

variable {fast os base auth fpcr j s c events o}

theorem MacCore.parent_text (h : MacCore fast os base auth fpcr j s c events o)
    (away : MacClear (s.sp) base (program os base ()).code.length) :
    (program os base ()).CodeLoaded o.cpu.mem := by
  have same := mac_text h.child.upper h.output away
  obtain ⟨al,hi,code⟩ := Crypto.ARM64.Imported.codeLoaded_iff.mp h.front.code
  apply Crypto.ARM64.Imported.codeLoaded_iff.mpr
  refine ⟨al,hi,?_⟩
  intro i inside
  have cell : o.cpu.mem.cells ((program os base ()).base + BitVec.ofNat 64 i) =
      s.mem.cells ((program os base ()).base + BitVec.ofNat 64 i) := same i inside
  simpa only [Memory.read8,Memory.perm,Memory.isLazyFree,cell] using code i inside

theorem MacCore.resume (h : MacCore fast os base auth fpcr j s c events o)
    (away : MacClear (s.sp) base (program os base ()).code.length) :
    LinkedExecution (program os base) o.cpu (decodedEvents (saveTag (replacesKey j)) o.cpu) (macEnd j o) :=
  save_tag_replay j h.pc (h.parent_text away) h.result.live
    h.tag_access.1 h.tag_access.2

inductive MacPath (fast : Bool) (os : SignImage.ARM64.System) (base : BitVec 64) (auth : Authority) (fpcr : BitVec 32) (j : MacIndex) (s : State) (c : Mac) :
    List Crypto.ARM64.Imported.InstructionObservation → State → Prop where
  | run {events o} (core : MacCore fast os base auth fpcr j s c events o)
      (start : LinkedExecution (program os base) s (launchEvents os j s) (macEntry os j s))
      (finish : LinkedExecution (program os base) o.cpu (decodedEvents (saveTag (replacesKey j)) o.cpu) (macEnd j o)) :
    MacPath fast os base auth fpcr j s c (macEvents os j s events o) (macEnd j o)

theorem mac_path (fpcr : BitVec 32) (h : LaunchAccess os base j s)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) (s.sp) (macEntry os j s) auth)
    {k v tail : ByteArray} (req : RequestReady (macKind j) s.mem (s.sp)
      (s.readReg64 .x10) (s.readReg64 .x9) k v tail)
    (away : MacClear (s.sp) base (program os base ()).code.length) :
    ∃ o events, MacPath fast os base auth fpcr j s (request (macKind j) (s.readReg64 .x10) k v tail) events o := by
  obtain ⟨o,events,core⟩ := mac_core fpcr h env req
  exact ⟨_,_,.run core (launch_replay h) (core.resume away)⟩

theorem MacPath.result {t} (p : MacPath fast os base auth fpcr j s c events t) :
    MacFinished j base s t c := by
  cases p with
  | run h _ _ => exact h.finished

theorem MacPath.public {other auth' t d ys u v}
    (p : MacPath fast os base auth fpcr j s c events u)
    (q : MacPath fast os base auth' other j t d ys v)
    (same : s.sp = t.sp) (sizes : shape c = shape d) : events = ys := by
  cases p with
  | run h _ _ =>
    cases q with
    | run g _ _ => exact mac_events_public h g same sizes

end Crypto.Secp256k1.Sign.ARM64
