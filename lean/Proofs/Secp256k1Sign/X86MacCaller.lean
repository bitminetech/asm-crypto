import Proofs.Secp256k1Sign.MacLayout
import Proofs.Secp256k1Sign.X86MacChild

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.HMACSHA256
open Crypto.HMACSHA256.X86_64
open Crypto.Reference
open Crypto.Baseline (Authority Region)
open X86
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

structure MacEnvironment (fast : Bool) (os : KeyProfile.System) (base sp : BitVec 64) (s : Cpu) (authority : Authority) : Prop where
  lower : 896 ≤ sp.toNat
  upper : sp.toNat + 424 ≤ 2^64
  align : sp.toNat % 16 = 0
  separate : ∀ p, MacCell sp p → ¬ ProfileEntryImages fast os base p
  range : ∀ p, MacCell sp p → authority.readable p ∧ authority.writable p ∧ canonical p = true
  direction : s.flags.df = false
  shaAligned : (profileEntrySHA fast os base).toNat % 16 = 0
  entryTextValid : (entryImage base).Valid
  keyTextValid : (profileEntryKeyText fast os base).Valid
  finishTextValid : (profileEntryFinishText fast os base).Valid
  shaTextValid : (profileEntrySHAText fast os base).Valid
  codeCanonical : ∀ p, ProfileEntryImages fast os base p → canonical p = true
  returnCanonical : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  shaRead : ∀ p, (profileEntrySHAText fast os base).Contains p → authority.readable p
  execute : ∀ p, ProfileEntryImages fast os base p → authority.executable p
  entryLoaded : entry.Loaded (routineAddress base entry) s.mem.read
  keyLoaded : (KeyProfile.x86Key os fast).Loaded (routineAddress base Crypto.HMACSHA256.X86_64.key) s.mem.read
  finishLoaded : (FinishProfile.x86Finish os fast).Loaded (routineAddress base Crypto.HMACSHA256.X86_64.finish) s.mem.read
  shaLoaded : finishSHALoaded fast (profileEntrySHA fast os base) s

structure MacResources (fast : Bool) (os : KeyProfile.System) (base sp : BitVec 64) (s : Cpu) (authority : Authority) : Prop extends MacEnvironment fast os base sp s authority where
  ptr : MacPointers s sp
  key : s.regs.get .rdi = sp
  msg : s.regs.get .rsi = sp + 64#64
  pc : s.rip = routineAddress base entry
  live : s.ms = none

theorem mac_caller {fast os base sp s authority} {c : Mac}
    (g : MacResources fast os base sp s authority) (enc : MacFrame (byteView s.mem) sp c)
    (ks : c.k.size = 32) (ms : c.m.size ≤ 97) :
    ProfileEntryCaller fast os base s c.key c.message 56 128 200 authority := by
  have valid := c.valid ks ms
  have l : MacLayout sp (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)
      (s.regs.get .rdx) (s.regs.get .rcx) 8 (profileEntryFrameBytes fast) :=
    mac_layout g.ptr.lower g.ptr.upper g.align (by decide) (by cases fast <;> decide)
      (by simpa using g.ptr.stack) g.key g.msg g.ptr.scratch g.ptr.tag
  exact {
    keyLayout := valid.1
    messageLayout := valid.2.1
    keyFits := by simp [Mac.key]
    messageFits := by simp [Mac.message]
    keySize := by simp [Mac.key]
    messageSize := by simp [Mac.message]
    keyLength := by change c.k.size < _; omega
    messageLength := by change c.m.size < _; omega
    encodedKey := by rw [g.key];exact enc.key
    encodedMessage := by rw [g.msg];exact enc.message
    capacityAt := by rw [byteView_read64,g.ptr.scratch];exact enc.capacity
    capacityMin := by decide
    capacitySize := by decide
    pc := g.pc
    live := g.live
    direction := g.direction
    available := l.available
    aligned := l.aligned
    keyAligned := l.keyAligned
    messageAligned := l.messageAligned
    scratchAligned := l.scratchAligned
    macAligned := l.macAligned
    shaAligned := g.shaAligned
    keyValid := l.keyValid
    messageValid := l.messageValid
    scratchValid := l.scratchValid
    macValid := l.macValid
    returnValid := l.returnValid
    entryTextValid := g.entryTextValid
    keyTextValid := g.keyTextValid
    finishTextValid := g.finishTextValid
    shaTextValid := g.shaTextValid
    stackKey := l.stackKey
    stackMessage := l.stackMessage
    stackScratch := l.stackScratch
    stackMac := l.stackMac
    returnMac := l.returnMac
    returnScratch := l.returnScratch
    scratchKey := l.scratchKey
    scratchMessage := l.scratchMessage
    scratchMac := l.scratchMac
    macKey := l.macKey
    macMessage := l.macMessage
    stackText := fun p h => g.separate p (l.stackRange p h)
    scratchText := fun p h => g.separate p (l.scratchRange p h)
    macText := fun p h => g.separate p (l.macRange p h)
    keyCanonical := fun p h => (g.range p (l.keyRange p h)).2.2
    messageCanonical := fun p h => (g.range p (l.messageRange p h)).2.2
    scratchCanonical := fun p h => (g.range p (l.scratchRange p h)).2.2
    macCanonical := fun p h => (g.range p (l.macRange p h)).2.2
    stackCanonical := fun p h => (g.range p (l.stackRange p h)).2.2
    codeCanonical := g.codeCanonical
    returnCanonical := g.returnCanonical
    keyRead := fun p h => (g.range p (l.keyRange p h)).1
    messageRead := fun p h => (g.range p (l.messageRange p h)).1
    scratchRead := fun p h => (g.range p (l.scratchRange p h)).1
    scratchWrite := fun p h => (g.range p (l.scratchRange p h)).2.1
    macWrite := fun p h => (g.range p (l.macRange p h)).2.1
    stackRead := fun p h => (g.range p (l.stackRange p h)).1
    stackWrite := fun p h => (g.range p (l.stackRange p h)).2.1
    returnRead := fun p h => ⟨(g.range p (l.returnRange p h)).1,(g.range p (l.returnRange p h)).2.2⟩
    shaRead := g.shaRead
    execute := g.execute
    entryLoaded := g.entryLoaded
    keyLoaded := g.keyLoaded
    finishLoaded := g.finishLoaded
    shaLoaded := g.shaLoaded
  }

end Crypto.Secp256k1.Sign.X86_64
