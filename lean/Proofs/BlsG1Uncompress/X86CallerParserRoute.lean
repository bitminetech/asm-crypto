import Proofs.BlsG1Uncompress.X86CallerFiniteParser
import Proofs.BlsG1Uncompress.X86StatusReplay

set_option maxRecDepth 24000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def parserRouteOffset (s : Cpu) : Val :=
  if Crypto.BlsFpFromBytes.status (maskedCallerEncoded s) = 0 then 0x198 else 0x3ea

structure ParserRouteFacts (base : Val) (s out : Cpu) : Prop where
  pc : out.rip = base + parserRouteOffset s
  stack : out.regs.get .rsp = s.regs.get .rsp - 264#64
  live : out.ms = none
  checkpoint : BeforeOutput s out
  value : ∀ decoded, Crypto.BlsFpFromBytes.reference (maskedCallerEncoded s) = some decoded →
    (readLimbs out.mem (out.regs.get .rsp)).bytes = decoded

theorem parser_route_result {base : Val} {s parsed out : Cpu}
    (parser : CallerParserFacts base s parsed) (route : Routed .parse parsed out) :
    ParserRouteFacts base s out := by
  refine ⟨?_, ?_, route.live, ?_, ?_⟩
  · rw [route.pc, parser.pc, parser.status, parserRouteOffset]
    split <;> rw [BitVec.add_assoc] <;> rfl
  · rw [route.registers, parser.stack]
  · exact parser.checkpoint.advance
      (congrArg (fun regs => regs.get .rbp) route.registers)
      (congrArg (fun regs => regs.get .r12) route.registers)
      (fun p _ => congrArg (fun m => m.read p) route.memory)
  · rw [route.registers, route.memory]
    exact parser.value

theorem caller_parser_route_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64) :
    ∃ x y events,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events y ∧
      ParserRouteFacts base a x ∧ ParserRouteFacts base b y ∧ events.length ≤ 10102 := by
  have parsed : ∃ x y events,
      LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events y ∧
      CallerParserFacts base a x ∧ CallerParserFacts base b y ∧ events.length ≤ 10100 := by
    cases fast
    · exact standard_caller_parser_paired left right stackEq inputEq header encoded compressed finite
    · exact adx_caller_parser_paired left right stackEq inputEq header encoded compressed finite
  obtain ⟨x, y, _, pa, pb, fa, fb, parseCount⟩ := parsed
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  obtain ⟨events, ra, rb, za, zb, statusCount⟩ := status_paired fast .parse x y fa.pc fb.pc fa.live fb.live
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
    (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB (caller_wrapper_target left 0x3ea (by cases fast <;> decide +kernel))
  exact ⟨_, _, _, pa.append (wrapper_in_complete ra), pb.append (wrapper_in_complete rb),
    parser_route_result fa za, parser_route_result fb zb, by simp only [List.length_append]; omega⟩

end Crypto.BlsG1Uncompress.X86_64
