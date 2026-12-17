import Proofs.BlsG2Uncompress.X86ProfileInfinityReturn

set_option maxRecDepth 24000
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

variable {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}

def afterTest (test : HeaderTest) (s : Cpu) := execute [test.check, test.branch] s

def afterInfinityHeader (s : Cpu) :=
  afterTest .infinityHeader (afterTest .infinity (afterTest .compressed s))

def infinityScanned (s : Cpu) := execute tailScan (afterInfinityHeader s)
def infinityAfterTail (s : Cpu) := execute (StatusSite.tail.path) (infinityScanned s)
def inputBytes (s : Cpu) := ARM64.readMemoryBytes (byteView s.mem) (s.regs.get .rbx)
def tailOK (s : Cpu) := EthLib.Cryptography.Bls.tailAllZero (EthLib.Base.packBytes (inputBytes s)) 1
def tailDestination (ok : Bool) : Nat := if ok then 0x88 else 0x5c3

structure TailFacts (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  memory : t.mem = s.mem

theorem tail_facts {s u v w : Cpu} (regs : u.regs = s.regs) (mem : u.mem = s.mem)
    (scan : Scanned u v) (route : Routed .tail v w) : TailFacts s w := by
  exact ⟨by rw [route.registers, scan.stack, regs], by rw [route.registers, scan.output, regs],
    route.memory.trans (scan.memory.trans mem)⟩

theorem tail_pc {s u v : Cpu} (pc : u.rip = base + 0x7f#64)
    (value : u.regs.get .rax = 0 ↔ tailOK s = true) (route : Routed .tail u v) :
    v.rip = base + BitVec.ofNat 64 (tailDestination (tailOK s)) := by
  rw [route.pc, pc, if_congr value rfl rfl, BitVec.add_assoc]
  cases tailOK s <;> rfl

theorem profile_paired_scan_and_tail (c : ProfileInfinityCursor fast base rightsA rightsB 0x1b a b)
    (ea : CodeAuthority (instructions fast) base rightsA) (eb : CodeAuthority (instructions fast) base rightsB)
    (invalid : X86.canonical (base + 0x5c3#64) = true) (finite : X86.canonical (base + 0x1b6#64) = true)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (out : a.regs.get .rbp = b.regs.get .rbp) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (infinityAfterTail a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (infinityAfterTail b) ∧ events.length = 24 ∧
      StoreCursor fast base (tailDestination (tailOK a)) (infinityAfterTail a) (infinityAfterTail b) ∧
      TailFacts a (infinityAfterTail a) ∧ TailFacts b (infinityAfterTail b) := by
  obtain ⟨ev, x, y, sa, sb, d, n, ra, rb, ma, mb⟩ :=
    profile_paired_infinity_header_and_scan fast a b c ea eb invalid finite
  have pa : (infinityScanned a).rip = base + 0x7f#64 := by
    exact sa.pc.trans ((congrArg (· + 61#64) d.pcA).trans (by rw [BitVec.add_assoc]; rfl))
  have pb : (infinityScanned b).rip = base + 0x7f#64 := by
    exact sb.pc.trans ((congrArg (· + 61#64) d.pcB).trans (by rw [BitVec.add_assoc]; rfl))
  have ia := x.keeps_code ⟨ea.code, ea.separate⟩ c.imageA
  have ib := y.keeps_code ⟨eb.code, eb.separate⟩ c.imageB
  obtain ⟨f, p, q, va, vb, l⟩ := status_paired fast .tail (infinityScanned a) (infinityScanned b)
    pa pb sa.live sb.live ia ib ea eb invalid
  have left := tail_facts ra ma sa va
  have right := tail_facts rb mb sb vb
  have za : (infinityScanned a).regs.get .rax = 0#64 ↔ tailOK a = true := by
    exact (scanned_infinity_bytes _ d.aliveA).trans (by rw [ma, ra]; rfl)
  have zb : (infinityScanned b).regs.get .rax = 0#64 ↔ tailOK a = true := by
    exact (scanned_infinity_bytes _ d.aliveB).trans (by rw [mb, rb, ← c.sameTail]; rfl)
  exact ⟨ev ++ f, x.append p, y.append q, (by rw [List.length_append, n, l]),
    ⟨tail_pc pa za va, tail_pc pb zb vb,
      p.keeps_code ⟨ea.code, ea.separate⟩ ia, q.keeps_code ⟨eb.code, eb.separate⟩ ib,
      va.live, vb.live, left.stack.trans (stack.trans right.stack.symm),
      left.output.trans (out.trans right.output.symm)⟩, left, right⟩

#print axioms tail_facts
#print axioms tail_pc
#print axioms profile_paired_scan_and_tail

end Crypto.BlsG2Uncompress.X86_64
