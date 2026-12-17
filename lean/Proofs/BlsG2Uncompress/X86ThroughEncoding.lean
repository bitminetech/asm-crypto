import Proofs.BlsG2Uncompress.X86ParserInput
import Proofs.BlsG2Uncompress.X86EncodingAccess

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

structure HighEntry (fast : Bool) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = CallSite.parseHigh.target fast base
  live : t.ms = none
  first : t.regs.get .rdi = s.regs.get .rsp + 288#64
  second : t.regs.get .rsi = s.regs.get .rsp + 48#64
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  link : t.mem.readSize .q (t.regs.get .rsp) = base + 0x283#64
  high : (readWords (byteView t.mem) (t.regs.get .rdi)).bytes = highBytes (inputBytes s)
  low : (readWords (byteView t.mem) (s.regs.get .rsp + 336#64)).bytes = lowBytes (inputBytes s)

theorem high_entry {u : Cpu} (h : HeaderState fast base 0x1b6 a s)
    (m : MaskedInput base s t) (e : Entered fast base .parseHigh t u) :
    HighEntry fast base a u := by
  have sp : t.regs.get .rsp = a.regs.get .rsp := by rw [m.stack, h.registers]
  have bytes : inputBytes s = inputBytes a := by rw [inputBytes, inputBytes, h.memory, h.registers]
  obtain ⟨x, y⟩ := e.high m
  rw [bytes] at x
  rw [bytes, sp] at y
  refine ⟨e.pc, e.live, e.first.trans (congrArg (· + 288#64) sp), e.second.trans (congrArg (· + 48#64) sp),
    ?_, ?_, ?_, e.stack.trans (congrArg (· - 8#64) sp), e.link, x, y⟩
  · rw [e.input, m.input, h.registers]
  · rw [e.output, m.output, h.registers]
  · rw [e.header, m.header, h.registers]

theorem LinkAccess.transfer (link : LinkAccess ra a)
    (h : HeaderState fast base 0x1b6 a s) (m : MaskedInput base s t) : LinkAccess ra t := by
  unfold LinkAccess
  rw [m.stack, h.registers]
  exact link

theorem HeaderPair.through_encoding (c : HeaderPair fast base ra rb a b)
    (compressed : (headerByte a).getLsbD 7 = true) (ordinary : (headerByte a).getLsbD 6 = false)
    (same : a.regs.get .rbx = b.regs.get .rbx)
    (aa : EncodingArea ra a) (ab : EncodingArea rb b)
    (la : LinkAccess ra a) (lb : LinkAccess rb b)
    (target : X86.canonical (CallSite.parseHigh.target fast base) = true) :
    ∃ sa sb events, LinkedReplay (profileWrapperFamily fast base) ra a events sa ∧
      LinkedReplay (profileWrapperFamily fast base) rb b events sb ∧
      events.length ≤ 59 ∧ HighEntry fast base a sa ∧ HighEntry fast base b sb := by
  obtain ⟨s, t, _, frontA, frontB, n, h, k⟩ := c.ordinary compressed ordinary
  obtain ⟨_, copyA, copyB, m, x, y⟩ := encoding_paired h k c.ea c.eb
    ((aa.transfer h).access h.alive) ((ab.transfer k).access k.alive) same c.cursor.stack
  have stack : (afterMask s).regs.get .rsp = (afterMask t).regs.get .rsp := by
    rw [x.stack, y.stack, h.registers, k.registers, c.cursor.stack]
  have codeS := copyA.keeps_code ⟨c.ea.code, c.ea.separate⟩ h.loaded
  have it := copyB.keeps_code ⟨c.eb.code, c.eb.separate⟩ k.loaded
  obtain ⟨_, callA, callB, z⟩ := invoke_paired .parseHigh x.pc y.pc x.live y.live stack codeS it c.ea c.eb
    ((la.transfer h x).invoke .parseHigh x.pc x.live c.ea) ((lb.transfer k y).invoke .parseHigh y.pc y.live c.eb)
  refine ⟨_, _, _, (frontA.append copyA).append callA, (frontB.append copyB).append callB, ?_,
    high_entry h x (entered_effect .parseHigh x.pc x.live target),
    high_entry k y (entered_effect .parseHigh y.pc y.live target)⟩
  rw [List.length_append, List.length_append, n, m]
  omega

#print axioms high_entry
#print axioms LinkAccess.transfer
#print axioms HeaderPair.through_encoding

end Crypto.BlsG2Uncompress.X86_64
