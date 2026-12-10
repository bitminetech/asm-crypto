import Proofs.BlsG1Uncompress.X86ProfileEncoding
import Proofs.BlsG1Uncompress.X86StandardParserReplay
import Proofs.BlsG1Uncompress.X86StandardParserActual
import Proofs.BlsG1Uncompress.X86ADXParserActual

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

def profileParserEntryState : Bool → Cpu → Cpu
  | false => standardParserEntryState
  | true => adxParserEntryState

def ParserCallAccess (fast : Bool) (rights : Authority) (s : Cpu) : Prop :=
  match fast with
  | false =>
    let ready := execute standardParserArgs s
    DataGrants rights standardParserArgs s ∧
      PermittedAccesses rights ready CallSite.parse.call [⟨true, ready.regs.get .rsp - 8#64, 8⟩]
  | true =>
    let mid := step adxParserFirst s
    let ready := step adxParserSecond mid
    PermittedAccesses rights s adxParserFirst [] ∧
      PermittedAccesses rights mid adxParserSecond [] ∧
      PermittedAccesses rights ready adxParserCall [⟨true, ready.regs.get .rsp - 8#64, 8⟩]

theorem profile_parser_setup_call_paired (fast : Bool) {base : Val} {rightsA rightsB : Authority}
    (a b : Cpu) (pcA : a.rip = base + 0x17e#64) (pcB : b.rip = base + 0x17e#64)
    (stack : a.regs.get .rsp = b.regs.get .rsp)
    (imageA : loaded (profileWrapperBytes fast) base a) (imageB : loaded (profileWrapperBytes fast) base b)
    (codeA : CodeAuthority (profileWrapperBytes fast) base rightsA)
    (codeB : CodeAuthority (profileWrapperBytes fast) base rightsB)
    (liveA : a.ms = none) (liveB : b.ms = none)
    (accessA : ParserCallAccess fast rightsA a) (accessB : ParserCallAccess fast rightsB b) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsA a events (profileParserEntryState fast a) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsB b events (profileParserEntryState fast b) ∧ events.length = 3 := by
  cases fast
  · exact parse_setup_call_paired a b pcA pcB stack imageA imageB codeA codeB liveA liveB
      accessA.1 accessB.1 accessA.2 accessB.2
  · exact adx_parser_setup_call_paired a b pcA pcB stack imageA imageB liveA liveB
      accessA.1 accessB.1 accessA.2.1 accessB.2.1 accessA.2.2 accessB.2.2

structure ProfileFiniteAccess (fast : Bool) (rights : Authority) (s : Cpu) : Prop where
  source : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx) 6).Valid
  dest : (Crypto.BlsG1Neg.copyRegion (maskedArea s) 6).Valid
  apart : (Crypto.BlsG1Neg.copyRegion (s.regs.get .rbx) 6).Disjoint (Crypto.BlsG1Neg.copyRegion (maskedArea s) 6)
  copy : DataGrants rights encodingCopy s
  mask : DataGrants rights [clearFlags] (afterEncoding s)
  call : ParserCallAccess fast rights (afterMask s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem profile_finite_call_paired (fast : Bool) {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x117#64) (pcT : t.rip = base + 0x117#64)
    (sameInput : s.regs.get .rbx = t.regs.get .rbx) (sameStack : s.regs.get .rsp = t.regs.get .rsp)
    (imageS : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base t)
    (codeS : CodeAuthority (profileWrapperBytes fast) base rightsS) (codeT : CodeAuthority (profileWrapperBytes fast) base rightsT)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (accessS : ProfileFiniteAccess fast rightsS s) (accessT : ProfileFiniteAccess fast rightsT t) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsS s events (profileParserEntryState fast (afterMask s)) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsT t events (profileParserEntryState fast (afterMask t)) ∧
      (Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView (afterMask s).mem) (maskedArea s)).bytes =
        (Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView s.mem) (s.regs.get .rbx)).bytes.set 0
          ((Crypto.BlsFpNeg.ARM64.readWords (Crypto.X86_64.byteView s.mem) (s.regs.get .rbx)).bytes[0] &&& 0x1f) ∧ events.length = encodingCopy.length + 4 := by
  have factsS := copy_encoding s liveS accessS.source accessS.dest accessS.apart
  have factsT := copy_encoding t liveT accessT.source accessT.dest accessT.apart
  obtain ⟨front, runS, runT, countCopy⟩ := profile_encoding_paired fast s t pcS pcT sameInput sameStack imageS imageT codeS codeT liveS liveT
    accessS.source accessT.source accessS.dest accessT.dest accessS.apart accessT.apart accessS.copy accessT.copy
  have atS : (afterEncoding s).rip = base + 0x176#64 := by change (execute encodingCopy s).rip = _; rw [factsS.pc, pcS, BitVec.add_assoc]; rfl
  have atT : (afterEncoding t).rip = base + 0x176#64 := by change (execute encodingCopy t).rip = _; rw [factsT.pc, pcT, BitVec.add_assoc]; rfl
  have stack' : (afterEncoding s).regs.get .rsp = (afterEncoding t).regs.get .rsp := factsS.stack.trans (sameStack.trans factsT.stack.symm)
  have loadedS := runS.keeps_code ⟨codeS.code, codeS.separate⟩ imageS
  have loadedT := runT.keeps_code ⟨codeT.code, codeT.separate⟩ imageT
  obtain ⟨mid, maskS, maskT, countMask⟩ := profile_clear_flags_paired fast _ _ atS atT stack' loadedS loadedT codeS codeT factsS.live factsT.live accessS.mask accessT.mask
  have maskFactsS := clear_effect (afterEncoding s) factsS.live
  have maskFactsT := clear_effect (afterEncoding t) factsT.live
  have maskPcS : (afterMask s).rip = base + 0x17e#64 := by change (step clearFlags (afterEncoding s)).rip = _; rw [maskFactsS.1, atS, BitVec.add_assoc]; rfl
  have maskPcT : (afterMask t).rip = base + 0x17e#64 := by change (step clearFlags (afterEncoding t)).rip = _; rw [maskFactsT.1, atT, BitVec.add_assoc]; rfl
  have maskStack : (afterMask s).regs.get .rsp = (afterMask t).regs.get .rsp := by
    change (step clearFlags (afterEncoding s)).regs.get .rsp = (step clearFlags (afterEncoding t)).regs.get .rsp
    rw [maskFactsS.2.1, maskFactsT.2.1]; exact stack'
  have loadedS' := maskS.keeps_code ⟨codeS.code, codeS.separate⟩ loadedS
  have loadedT' := maskT.keeps_code ⟨codeT.code, codeT.separate⟩ loadedT
  obtain ⟨back, callS, callT, countCall⟩ := profile_parser_setup_call_paired fast _ _ maskPcS maskPcT maskStack loadedS' loadedT'
    codeS codeT maskFactsS.2.2.1 maskFactsT.2.2.1 accessS.call accessT.call
  exact ⟨(front ++ mid) ++ back, (runS.append maskS).append callS, (runT.append maskT).append callT,
    masked_encoding s liveS accessS.source accessS.dest accessS.apart, by simp only [List.length_append, countCopy, countMask, countCall]⟩

end Crypto.BlsG1Uncompress.X86_64
