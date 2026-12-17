import Proofs.BlsG2Uncompress.X86HeaderReject
import Proofs.BlsG2Uncompress.X86HeaderEntry

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b : Cpu}

def InputAccess (r : Authority) (s : Cpu) : Prop :=
  ∀ j < 96, X86.canonical (s.regs.get .rbx + BitVec.ofNat 64 j) = true ∧
    r.readable (s.regs.get .rbx + BitVec.ofNat 64 j)

theorem HeaderPair.tail (c : HeaderPair fast base ra rb a b)
    (head : headerByte a = 0xc0#8) (same : a.regs.get .rbx = b.regs.get .rbx)
    (aa : InputAccess ra a) (ab : InputAccess rb b) :
    TailEntry fast base ra rb a b := by
  have ha : (inputBytes a)[0] = 0xc0 := by
    have cast : ∀ v : UInt8, v.toBitVec = 0xc0#8 → v = 0xc0 := by
      rintro ⟨v⟩ h
      change v = 0xc0#8 at h
      subst v
      rfl
    exact cast (inputBytes a)[0] head
  have hb : (inputBytes b)[0] = 0xc0 := by rw [← c.data]; exact ha
  refine ⟨⟨c.cursor.pcA, c.cursor.pcB, c.cursor.imageA, c.cursor.imageB,
    c.cursor.liveA, c.cursor.liveB, ?_, ?_, same, ?_, aa, ab⟩,
    c.ea, c.eb, c.invalid, c.finite, c.cursor.stack, c.cursor.output, ha, hb⟩
  · rw [c.headA, head]; rfl
  · rw [c.headB, headerByte, hb]; rfl
  · change tailOK a = tailOK b
    rw [tailOK, tailOK, c.data]

#print axioms HeaderPair.tail

end Crypto.BlsG2Uncompress.X86_64
