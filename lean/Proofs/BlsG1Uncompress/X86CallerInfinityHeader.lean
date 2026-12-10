import Proofs.BlsG1Uncompress.X86CallerFiniteReject
import Proofs.BlsG1Uncompress.X86CallerFiniteReference
import Proofs.BlsG1Uncompress.X86ProfileInfinityReturn

set_option maxRecDepth 24000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open EthLib.Base (packBytes)
open EthLib.Cryptography.Bls (tailAllZero)

def HeaderTest.dispatch (test : HeaderTest) (s : Cpu) : Cpu := execute [test.check, test.branch] s

def HeaderTest.targetOffset : HeaderTest → Nat
  | .compressed | .infinityHeader => 0x3ea
  | .infinity => 0x117

private theorem caller_header_dispatch {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu} {events}
    (test : HeaderTest) (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (pa : LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a events s)
    (pb : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b events t)
    (pcA : s.rip = base + BitVec.ofNat 64 test.offset) (pcB : t.rip = base + BitVec.ofNat 64 test.offset)
    (liveA : s.ms = none) (liveB : t.ms = none) (same : s.regs.get .r12 = t.regs.get .r12) :
    ∃ es, LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a es (test.dispatch s) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b es (test.dispatch t) ∧
      HeaderRoute s (test.dispatch s) test ∧ HeaderRoute t (test.dispatch t) test ∧ es.length = events.length + 2 := by
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  have target := caller_wrapper_target left test.targetOffset (by cases fast <;> cases test <;> decide +kernel)
  have delta : BitVec.ofNat 64 test.offset + (13#64 + test.displacement) = BitVec.ofNat 64 test.targetOffset := by
    cases test <;> decide
  have atTarget (u : Cpu) (pc : u.rip = base + BitVec.ofNat 64 test.offset) :
      canonical (u.rip + 13#64 + test.displacement) = true := by
    rw [pc, show base + BitVec.ofNat 64 test.offset + 13#64 + test.displacement =
      base + (BitVec.ofNat 64 test.offset + (13#64 + test.displacement)) by simp only [BitVec.add_assoc], delta]
    exact target
  obtain ⟨_, aa, bb, fa, fb, _, count⟩ := profile_paired_header_linked fast test s t pcA pcB
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA) (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB liveA liveB same (atTarget s pcA) (atTarget t pcB)
  exact ⟨_, pa.append (wrapper_in_complete aa), pb.append (wrapper_in_complete bb), fa, fb, by simp only [List.length_append, count]⟩

structure BeforeInfinity (o t : Cpu) : Prop where
  checkpoint : BeforeOutput o t
  stack : t.regs.get .rsp = o.regs.get .rsp - 264#64
  input : t.regs.get .rbx = o.regs.get .rdi
  live : t.ms = none

private theorem BeforeInfinity.branch {o s t : Cpu} {test : HeaderTest}
    (f : BeforeInfinity o s) (e : HeaderRoute s t test) : BeforeInfinity o t :=
  ⟨f.checkpoint.advance (by rw [e.registers]) (by rw [e.registers]) (fun _ _ => by rw [e.memory]),
    by rw [e.registers, f.stack], by rw [e.registers, f.input], e.live⟩

def infinityHeaderState (s : Cpu) :=
  HeaderTest.infinityHeader.dispatch
    (HeaderTest.infinity.dispatch (HeaderTest.compressed.dispatch (callerHeaderState s)))

theorem caller_infinity_header_paired {fast : Bool} {base : Val} {ra rb : Authority} {a b : Cpu}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (infinity : (callerHeaderState a).regs.get .r12 &&& 64#64 ≠ 0#64) :
    ∃ es, let target := if (callerHeaderState a).regs.get .r12 = 192#64 then 0x42#64 else 0x3ea#64
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a es (infinityHeaderState a) ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b es (infinityHeaderState b) ∧
      BeforeInfinity a (infinityHeaderState a) ∧ BeforeInfinity b (infinityHeaderState b) ∧
      (infinityHeaderState a).rip = base + target ∧ (infinityHeaderState b).rip = base + target ∧ es.length = 16 := by
  obtain ⟨_, pa, pb, heads, atA, atB, la, lb, opening⟩ := paired_caller_header left right stackEq inputEq header
  have fa : BeforeInfinity a (callerHeaderState a) :=
    ⟨caller_header_before_output left, (caller_header_frame a left.live).1, (caller_header_pointers a left.live).1, la⟩
  have fb : BeforeInfinity b (callerHeaderState b) :=
    ⟨caller_header_before_output right, (caller_header_frame b right.live).1, (caller_header_pointers b right.live).1, lb⟩
  obtain ⟨_, aa, ab, ea, eb, compressedCount⟩ := caller_header_dispatch .compressed left right pa pb atA atB la lb heads
  have nextA : (HeaderTest.compressed.dispatch (callerHeaderState a)).rip = base + 0x28#64 := by
    rw [ea.pc, atA]; simp [HeaderTest.taken, compressed, BitVec.add_assoc]
  have nextB : (HeaderTest.compressed.dispatch (callerHeaderState b)).rip = base + 0x28#64 := by
    rw [eb.pc, ← heads, atB]; simp [HeaderTest.taken, compressed, BitVec.add_assoc]
  have sa := fa.branch ea
  have sb := fb.branch eb
  have same : ∀ {s t : Cpu}, BeforeInfinity a s → BeforeInfinity b t → s.regs.get .r12 = t.regs.get .r12 :=
    fun f g => f.checkpoint.header.trans (heads.trans g.checkpoint.header.symm)
  obtain ⟨_, ba, bb, ca, cb, infinityCount⟩ := caller_header_dispatch .infinity left right aa ab nextA nextB sa.live sb.live (same sa sb)
  have ta := sa.branch ca
  have tb := sb.branch cb
  have third {o s t : Cpu} (f : BeforeInfinity o s) (e : HeaderRoute s t .infinity)
      (atTest : s.rip = base + 0x28#64) (equ : (callerHeaderState o).regs.get .r12 = (callerHeaderState a).regs.get .r12) :
      t.rip = base + 0x35#64 := by
    rw [e.pc, atTest, f.checkpoint.header, equ]
    simp [HeaderTest.taken, infinity, BitVec.add_assoc]
  obtain ⟨_, ja, jb, ka, kb, headerCount⟩ := caller_header_dispatch .infinityHeader left right ba bb
    (third sa ca nextA rfl) (third sb cb nextB heads.symm) ta.live tb.live (same ta tb)
  have decision : HeaderTest.infinityHeader.taken ((callerHeaderState a).regs.get .r12) =
      decide ((callerHeaderState a).regs.get .r12 ≠ 192#64) := by
    rw [caller_header_octet left]
    have h (x : BitVec 8) : HeaderTest.infinityHeader.taken (x.zeroExtend 64) =
        decide (x.zeroExtend 64 ≠ 192#64) := by
      have all : ∀ i : Fin 256, let b : BitVec 8 := ⟨i⟩;
          HeaderTest.infinityHeader.taken (b.zeroExtend 64) = decide (b.zeroExtend 64 ≠ 192#64) := by decide +kernel
      exact all x.toFin
    exact h _
  have last {o s t : Cpu} (f : BeforeInfinity o s) (e : HeaderRoute s t .infinityHeader)
      (atTest : s.rip = base + 0x35#64) (equ : (callerHeaderState o).regs.get .r12 = (callerHeaderState a).regs.get .r12) :
      t.rip = base + (if (callerHeaderState a).regs.get .r12 = 192#64 then 0x42#64 else 0x3ea#64) := by
    rw [e.pc, atTest, f.checkpoint.header, equ, decision]
    by_cases exactHead : (callerHeaderState a).regs.get .r12 = 192#64 <;>
      simp [exactHead, HeaderTest.displacement, BitVec.add_assoc]
  exact ⟨_, ja, jb, ta.branch ka, tb.branch kb, last ta ka (third sa ca nextA rfl) rfl,
    last tb kb (third sb cb nextB heads.symm) heads.symm, by omega⟩

end Crypto.BlsG1Uncompress.X86_64

