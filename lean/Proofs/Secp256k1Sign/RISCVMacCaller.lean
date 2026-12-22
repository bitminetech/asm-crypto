import Proofs.Secp256k1Sign.MacLayout
import Proofs.Secp256k1Sign.RISCVMacChild

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.HMACSHA256
open Crypto.HMACSHA256.RISCV64
open Crypto.Reference
open Crypto.Baseline (Authority Region)
open Crypto.RISCV64 (CPU callerImage)

set_option maxRecDepth 18000
set_option maxHeartbeats 2800000

structure MacEnvironment (base sp : BitVec 64) (s : CPU) : Prop where
  lower : 896 ≤ sp.toNat
  upper : sp.toNat + 424 ≤ 2^64
  align : sp.toNat % 16 = 0
  separate : ∀ p, MacCell sp p → ¬ (callerImage (shaAddress base)).Contains p
  read : ∀ p, MacCell sp p → s.mem.canRead p 1 = true
  write : ∀ p, MacCell sp p → s.mem.canWrite p 1 = true
  returnsAligned : (s.reg 1#5).toNat % 2 = 0
  entryCode : RoutineGrant base entry s.mem
  keyCode : RoutineGrant base Crypto.HMACSHA256.RISCV64.key s.mem
  finishCode : RoutineGrant base Crypto.HMACSHA256.RISCV64.finish s.mem
  shaCode : ShaCode (shaAddress base) s.mem

structure MacResources (base sp : BitVec 64) (s : CPU) : Prop extends MacEnvironment base sp s where
  ptr : MacPointers s sp
  key : s.reg 10#5 = sp
  msg : s.reg 11#5 = sp + 64#64
  pc : s.pc = routineAddress base entry

theorem mac_caller {base sp s} {c : Mac}
    (g : MacResources base sp s) (enc : MacFrame s.mem sp c)
    (ks : c.k.size = 32) (ms : c.m.size ≤ 97) :
    EntryCall base s c.key c.message 56 128 200 := by
  have valid := c.valid ks ms
  have l : MacLayout sp (s.reg 2#5) (s.reg 10#5) (s.reg 11#5)
      (s.reg 12#5) (s.reg 13#5) 0 896 :=
    mac_layout g.ptr.lower g.ptr.upper g.align (by decide) (by decide)
      (by simpa using g.ptr.stack) g.key g.msg g.ptr.scratch g.ptr.tag
  have resources : EntryResources base s 56 128 200 := {
    stackAvailable := l.available
    stackAligned := l.aligned
    keyAligned := l.keyAligned
    messageAligned := l.messageAligned
    scratchAligned := l.scratchAligned
    macAligned := l.macAligned
    keyValid := l.keyValid
    messageValid := l.messageValid
    scratchValid := l.scratchValid
    macValid := l.macValid
    stackKey := l.stackKey
    stackMessage := l.stackMessage
    stackScratch := l.stackScratch
    stackMac := l.stackMac
    stackSha := fun p h => g.separate p (l.stackRange p h.1) h.2
    scratchKey := l.scratchKey
    scratchMessage := l.scratchMessage
    scratchMac := l.scratchMac
    macKey := l.macKey
    macMessage := l.macMessage
    macSha := fun p h => g.separate p (l.macRange p h.1) h.2
    keyRead := fun p h => g.read p (l.keyRange p h)
    messageRead := fun p h => g.read p (l.messageRange p h)
    scratchRead := fun p h => g.read p (l.scratchRange p h)
    scratchWrite := fun p h => g.write p (l.scratchRange p h)
    macWrite := fun p h => g.write p (l.macRange p h)
    stackRead := fun p h => g.read p (l.stackRange p h)
    stackWrite := fun p h => g.write p (l.stackRange p h)
  }
  exact {
    resources := resources
    pc := g.pc
    returnsAligned := g.returnsAligned
    keyLayout := valid.1
    messageLayout := valid.2.1
    keySize := by simp [Mac.key]
    messageSize := by simp [Mac.message]
    keyFits := by simp [Mac.key]
    messageFits := by simp [Mac.message]
    keyLength := by change c.k.size < _; omega
    messageLength := by change c.m.size < _; omega
    keyEncoded := by rw [g.key];exact enc.key
    messageEncoded := by rw [g.msg];exact enc.message
    capacityAt := by rw [g.ptr.scratch];exact enc.capacity
    capacityMin := by decide
    capacitySize := by decide
    entryCode := g.entryCode
    keyCode := g.keyCode
    finishCode := g.finishCode
    shaCode := g.shaCode
  }

end Crypto.Secp256k1.Sign.RISCV64
