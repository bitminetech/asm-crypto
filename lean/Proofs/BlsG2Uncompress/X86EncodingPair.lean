import Proofs.BlsG2Uncompress.X86HeaderTail
import Proofs.BlsG2Uncompress.X86ProfileEncoding

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}

structure EncodingAccess (r : Authority) (s : Cpu) : Prop where
  source : (copyRegion (s.regs.get .rbx) 12).Valid
  dest : (copyRegion (maskedArea s) 12).Valid
  apart : (copyRegion (s.regs.get .rbx) 12).Disjoint (copyRegion (maskedArea s) 12)
  copy : DataGrants r encodingCopy s
  clear : DataGrants r [clearFlags] (afterEncoding s)

structure MaskedInput (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + 0x271#64
  live : t.ms = none
  input : t.regs.get .rbx = s.regs.get .rbx
  output : t.regs.get .rbp = s.regs.get .rbp
  header : t.regs.get .r12 = s.regs.get .r12
  stack : t.regs.get .rsp = s.regs.get .rsp
  high : (readWords (byteView t.mem) (t.regs.get .rsp + 288#64)).bytes = highBytes (inputBytes s)
  low : (readWords (byteView t.mem) (t.regs.get .rsp + 336#64)).bytes = lowBytes (inputBytes s)

theorem EncodingAccess.effect (h : EncodingAccess ra s) (pc : s.rip = base + 0x1b6#64)
    (live : s.ms = none) : MaskedInput base s (afterMask s) := by
  have c : EncodingCopied s (afterEncoding s) := copy_encoding s live h.source h.dest h.apart
  obtain ⟨pos, regs, alive, _⟩ := clear_effect (afterEncoding s) c.live
  have ready := ARM64.parser_inputs (masked_encoding s live h.source h.dest h.apart)
  have stack : (afterMask s).regs.get .rsp = s.regs.get .rsp := by rw [afterMask, regs, c.stack]
  refine ⟨?_, alive, ?_, ?_, ?_, stack, ?_, ?_⟩
  · rw [afterMask, pos, c.pc, pc, BitVec.add_assoc, BitVec.add_assoc]; rfl
  · rw [afterMask, regs, c.input]
  · rw [afterMask, regs, c.output]
  · rw [afterMask, regs, c.header]
  · rw [stack]; exact ready.1
  · rw [stack]; simpa only [maskedArea, BitVec.add_assoc] using ready.2

theorem encoding_paired (ca : HeaderState fast base 0x1b6 a s) (cb : HeaderState fast base 0x1b6 b t)
    (ea : CodeAuthority (instructions fast) base ra) (eb : CodeAuthority (instructions fast) base rb)
    (aa : EncodingAccess ra s) (ab : EncodingAccess rb t)
    (input : a.regs.get .rbx = b.regs.get .rbx) (stack : a.regs.get .rsp = b.regs.get .rsp) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) ra s events (afterMask s) ∧
      LinkedReplay (profileWrapperFamily fast base) rb t events (afterMask t) ∧
      events.length = 51 ∧ MaskedInput base s (afterMask s) ∧ MaskedInput base t (afterMask t) := by
  have same : s.regs.get .rsp = t.regs.get .rsp := by rw [ca.registers, cb.registers, stack]
  obtain ⟨_, p, q, n⟩ := profile_encoding_paired fast s t ca.pointer cb.pointer
    (by rw [ca.registers, cb.registers, input]) same ca.loaded cb.loaded ea eb ca.alive cb.alive
    aa.source ab.source aa.dest ab.dest aa.apart ab.apart aa.copy ab.copy
  have x := copy_encoding s ca.alive aa.source aa.dest aa.apart
  have y := copy_encoding t cb.alive ab.source ab.dest ab.apart
  obtain ⟨_, r, u, m⟩ := profile_clear_flags_paired fast (base := base) (afterEncoding s) (afterEncoding t)
    (by rw [afterEncoding, x.pc, ca.pointer, BitVec.add_assoc]; rfl)
    (by rw [afterEncoding, y.pc, cb.pointer, BitVec.add_assoc]; rfl)
    (by rw [afterEncoding, afterEncoding, x.stack, y.stack, same])
    (p.keeps_code ⟨ea.code, ea.separate⟩ ca.loaded) (q.keeps_code ⟨eb.code, eb.separate⟩ cb.loaded)
    ea eb x.live y.live aa.clear ab.clear
  refine ⟨_, p.append r, q.append u, ?_, aa.effect ca.pointer ca.alive, ab.effect cb.pointer cb.alive⟩
  rw [List.length_append, n, m]
  rfl

#print axioms EncodingAccess.effect
#print axioms encoding_paired

end Crypto.BlsG2Uncompress.X86_64
