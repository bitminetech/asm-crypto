import Proofs.Secp256k1Sign.X86MacEnd
import Proofs.Secp256k1Sign.MacText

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

variable {fast os base auth j s c events o}

theorem MacCore.parent_text (h : MacCore fast os base auth j s c events o)
    (away : MacClear (s.regs.get .rsp) base (Crypto.Keccak256.byteLength (SignImage.X86_64.instructions os))) :
    BoundCode os base auth o := by
  have same := mac_text h.child.upper h.output away
  refine ⟨?_,h.front.code.rights⟩
  intro i hi
  have word : (byteView o.mem).read8 (base + BitVec.ofNat 64 i) =
      (byteView s.mem).read8 (base + BitVec.ofNat 64 i) := by
    unfold Arm64.Memory.read8
    rw [same i hi]
  exact (congrArg UInt8.ofBitVec word).trans (h.front.code.loaded i hi)

theorem MacCore.resume (h : MacCore fast os base auth j s c events o)
    (away : MacClear (s.regs.get .rsp) base (Crypto.Keccak256.byteLength (SignImage.X86_64.instructions os))) :
    LinkedReplay (family os base) auth o (parentTrace (saveTag (replacesKey j)) o) (macEnd j o) :=
  save_tag_replay j h.pc (h.parent_text away) h.result.live
    h.tag_access.1 h.tag_access.2

inductive MacPath (fast : Bool) (os : SignImage.X86_64.System) (base : BitVec 64) (auth : Authority) (j : MacIndex) (s : Cpu) (c : Mac) :
    List Crypto.X86_64.Event → Cpu → Prop where
  | run {events o} (core : MacCore fast os base auth j s c events o)
      (start : LinkedReplay (family os base) auth s (launchEvents os j s) (macEntry os j s))
      (finish : LinkedReplay (family os base) auth o (parentTrace (saveTag (replacesKey j)) o) (macEnd j o)) :
    MacPath fast os base auth j s c (macEvents os j s events o) (macEnd j o)

theorem mac_path (h : LaunchAccess os base auth j s)
    (env : MacEnvironment fast (macSystem os) (base + destination os .mac) (s.regs.get .rsp) (macEntry os j s) auth)
    {k v tail : ByteArray} (req : RequestReady (macKind j) (byteView s.mem) (s.regs.get .rsp)
      (s.regs.get .rbx) (s.regs.get .rdx) k v tail)
    (safe : ∀ p, ProfileEntryImages fast (macSystem os) (base + destination os .mac) p → ¬ auth.writable p)
    (away : MacClear (s.regs.get .rsp) base (Crypto.Keccak256.byteLength (SignImage.X86_64.instructions os))) :
    ∃ o events, MacPath fast os base auth j s (request (macKind j) (s.regs.get .rbx) k v tail) events o := by
  obtain ⟨o,events,core⟩ := mac_core h env req safe
  exact ⟨_,_,.run core (launch_replay h) (core.resume away)⟩

theorem MacPath.result {t} (p : MacPath fast os base auth j s c events t) :
    MacFinished j base s t c := by
  cases p with
  | run h _ _ => exact h.finished

theorem MacPath.public {auth' t d ys u v}
    (p : MacPath fast os base auth j s c events u)
    (q : MacPath fast os base auth' j t d ys v)
    (same : s.regs.get .rsp = t.regs.get .rsp) (sizes : shape c = shape d) : events = ys := by
  cases p with
  | run h _ _ =>
    cases q with
    | run g _ _ => exact mac_events_public h g same sizes

end Crypto.Secp256k1.Sign.X86_64
