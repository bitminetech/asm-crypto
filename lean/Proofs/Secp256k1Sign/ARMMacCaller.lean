import Proofs.Secp256k1Sign.MacLayout
import Proofs.Secp256k1Sign.ARMMacChild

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

structure MacEnvironment (fast : Bool) (os : KeyProfile.System) (base sp : BitVec 64) (s : Arm64.State) (authority : Authority) : Prop where
  lower : 896 ≤ sp.toNat
  upper : sp.toNat + 424 ≤ 2^64
  align : sp.toNat % 16 = 0
  separate : ∀ p, MacCell sp p → ¬ profileEntryLinked fast os base p
  read : ∀ p, MacCell sp p → authority.readable p ∧ s.mem.canRead p 1 = true
  write : ∀ p, MacCell sp p → authority.writable p ∧ s.mem.canWrite p 1 = true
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

structure MacResources (fast : Bool) (os : KeyProfile.System) (base sp : BitVec 64) (s : Arm64.State) (authority : Authority) : Prop extends MacEnvironment fast os base sp s authority where
  ptr : MacPointers s sp
  key : s.readReg64 .x0 = sp
  msg : s.readReg64 .x1 = sp + 64#64
  pc : s.pc = routineAddress base entry
  live : s.status = .Running

theorem mac_caller {fast os base sp s authority} {c : Mac}
    (g : MacResources fast os base sp s authority) (enc : MacFrame s.mem sp c)
    (ks : c.k.size = 32) (ms : c.m.size ≤ 97) :
    ProfileEntryCaller fast os base s c.key c.message 56 128 200 authority := by
  have valid := c.valid ks ms
  have l : MacLayout sp (s.sp) (s.readReg64 .x0) (s.readReg64 .x1)
      (s.readReg64 .x2) (s.readReg64 .x3) 0 (profileEntryFrameBytes fast) :=
    mac_layout g.ptr.lower g.ptr.upper g.align (by decide) (by cases fast <;> decide)
      (by simpa using g.ptr.stack) g.key g.msg g.ptr.scratch g.ptr.tag
  exact {
    pc := g.pc
    live := g.live
    keyLayout := valid.1
    keyFits := by simp [Mac.key]
    keySize := by simp [Mac.key]
    keyLength := by change c.k.size < _; omega
    keyEncoded := by rw [g.key];exact enc.key
    messageLayout := valid.2.1
    messageFits := by simp [Mac.message]
    messageSize := by simp [Mac.message]
    messageLength := by change c.m.size < _; omega
    messageEncoded := by rw [g.msg];exact enc.message
    capacityAt := by rw [g.ptr.scratch];exact enc.capacity
    capacityMin := by decide
    capacityBound := by decide
    aligned := l.aligned
    available := l.available
    keyAligned := l.keyAligned
    messageAligned := l.messageAligned
    scratchAligned := l.scratchAligned
    macAligned := l.macAligned
    keyValid := l.keyValid
    messageValid := l.messageValid
    scratchValid := l.scratchValid
    macValid := l.macValid
    entryValid := g.entryValid
    keyTextValid := g.keyTextValid
    finishTextValid := g.finishTextValid
    shaTextValid := g.shaTextValid
    stackKey := l.stackKey
    stackMessage := l.stackMessage
    stackScratch := l.stackScratch
    stackMac := l.stackMac
    stackCode := fun p h => g.separate p (l.stackRange p h)
    scratchKey := l.scratchKey
    scratchMessage := l.scratchMessage
    scratchMac := l.scratchMac
    scratchCode := fun p h => g.separate p (l.scratchRange p h)
    macKey := l.macKey
    macMessage := l.macMessage
    macCode := fun p h => g.separate p (l.macRange p h)
    keyRead := fun p h => g.read p (l.keyRange p h)
    messageRead := fun p h => g.read p (l.messageRange p h)
    scratchRead := fun p h => g.read p (l.scratchRange p h)
    scratchWrite := fun p h => g.write p (l.scratchRange p h)
    macWrite := fun p h => g.write p (l.macRange p h)
    stackRead := fun p h => g.read p (l.stackRange p h)
    stackWrite := fun p h => g.write p (l.stackRange p h)
    shaRead := g.shaRead
    codeExecute := g.codeExecute
    loaded := g.loaded
    keyLoaded := g.keyLoaded
    finishLoaded := g.finishLoaded
    shaLoaded := g.shaLoaded
  }

end Crypto.Secp256k1.Sign.ARM64
