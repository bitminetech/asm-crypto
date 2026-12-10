import Proofs.BlsG1Uncompress.X86CallerBeforeOutput
import Proofs.BlsG1Uncompress.X86CallerEncoding
import Proofs.BlsG1Uncompress.X86CallerReject

set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)

abbrev afterFiniteCompressed (s : Cpu) := execute [HeaderTest.compressed.check, HeaderTest.compressed.branch] s
abbrev afterFiniteHeader (s : Cpu) := execute [HeaderTest.infinity.check, HeaderTest.infinity.branch] (afterFiniteCompressed s)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem profile_finite_header_dispatch_paired (fast : Bool) {base : Val} {rightsS rightsT : Authority} (s t : Cpu)
    (pcS : s.rip = base + 0x1b#64) (pcT : t.rip = base + 0x1b#64)
    (header : s.regs.get .r12 = t.regs.get .r12)
    (compressed : s.regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : s.regs.get .r12 &&& 64#64 = 0#64)
    (imageS : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base s)
    (imageT : Crypto.X86_64.FieldReplay.loaded (profileWrapperBytes fast) base t)
    (codeS : CodeAuthority (profileWrapperBytes fast) base rightsS) (codeT : CodeAuthority (profileWrapperBytes fast) base rightsT)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (invalidTarget : canonical (base + 0x3ea#64) = true)
    (finiteTarget : canonical (base + 0x117#64) = true) :
    ∃ events, LinkedReplay (profileWrapperFamily fast base) rightsS s events (afterFiniteHeader s) ∧
      LinkedReplay (profileWrapperFamily fast base) rightsT t events (afterFiniteHeader t) ∧
      (afterFiniteHeader s).rip = base + 0x117#64 ∧ (afterFiniteHeader t).rip = base + 0x117#64 ∧
      (afterFiniteHeader s).regs = s.regs ∧ (afterFiniteHeader t).regs = t.regs ∧
      (afterFiniteHeader s).ms = none ∧ (afterFiniteHeader t).ms = none ∧
      (afterFiniteHeader s).mem = s.mem ∧ (afterFiniteHeader t).mem = t.mem ∧ events.length = 4 := by
  have ctargetS : canonical (s.rip + 13#64 + HeaderTest.compressed.displacement) = true := by
    rw [pcS]; simpa only [HeaderTest.displacement, BitVec.add_assoc, show 0x1b#64 + (13#64 + 0x3c2#64) = 0x3ea#64 from by decide] using invalidTarget
  have ctargetT : canonical (t.rip + 13#64 + HeaderTest.compressed.displacement) = true := by
    rw [pcT]; simpa only [HeaderTest.displacement, BitVec.add_assoc, show 0x1b#64 + (13#64 + 0x3c2#64) = 0x3ea#64 from by decide] using invalidTarget
  obtain ⟨a, runS, runT, routeS, routeT, _, firstCount⟩ := profile_paired_header_linked fast .compressed s t pcS pcT imageS imageT codeS codeT liveS liveT header ctargetS ctargetT
  have notTakenS : HeaderTest.compressed.taken (s.regs.get .r12) = false := by simp [HeaderTest.taken, compressed]
  have notTakenT : HeaderTest.compressed.taken (t.regs.get .r12) = false := by rw [← header]; exact notTakenS
  have p1s : (afterFiniteCompressed s).rip = base + 0x28#64 := by rw [routeS.pc, notTakenS, pcS, BitVec.add_assoc]; rfl
  have p1t : (afterFiniteCompressed t).rip = base + 0x28#64 := by rw [routeT.pc, notTakenT, pcT, BitVec.add_assoc]; rfl
  have imageS' := runS.keeps_code ⟨codeS.code, codeS.separate⟩ imageS
  have imageT' := runT.keeps_code ⟨codeT.code, codeT.separate⟩ imageT
  have nextHeader : (afterFiniteCompressed s).regs.get .r12 = (afterFiniteCompressed t).regs.get .r12 := by rw [routeS.registers, routeT.registers, header]
  have targetS : canonical ((afterFiniteCompressed s).rip + 13#64 + HeaderTest.infinity.displacement) = true := by
    rw [p1s]; simpa only [HeaderTest.displacement, BitVec.add_assoc, show 0x28#64 + (13#64 + 0xe2#64) = 0x117#64 from by decide] using finiteTarget
  have targetT : canonical ((afterFiniteCompressed t).rip + 13#64 + HeaderTest.infinity.displacement) = true := by
    rw [p1t]; simpa only [HeaderTest.displacement, BitVec.add_assoc, show 0x28#64 + (13#64 + 0xe2#64) = 0x117#64 from by decide] using finiteTarget
  obtain ⟨b, backS, backT, lastS, lastT, _, nextCount⟩ := profile_paired_header_linked fast .infinity _ _ p1s p1t imageS' imageT' codeS codeT routeS.live routeT.live nextHeader targetS targetT
  have takeS : HeaderTest.infinity.taken ((afterFiniteCompressed s).regs.get .r12) = true := by rw [routeS.registers]; simp [HeaderTest.taken, finite]
  have takeT : HeaderTest.infinity.taken ((afterFiniteCompressed t).regs.get .r12) = true := by rw [← nextHeader]; exact takeS
  have p2s : (afterFiniteHeader s).rip = base + 0x117#64 := by rw [lastS.pc, takeS, p1s]; simp [HeaderTest.displacement, BitVec.add_assoc]
  have p2t : (afterFiniteHeader t).rip = base + 0x117#64 := by rw [lastT.pc, takeT, p1t]; simp [HeaderTest.displacement, BitVec.add_assoc]
  exact ⟨a ++ b, runS.append backS, runT.append backT, p2s, p2t,
    lastS.registers.trans routeS.registers, lastT.registers.trans routeT.registers, lastS.live, lastT.live,
    lastS.memory.trans routeS.memory, lastT.memory.trans routeT.memory, by simp only [List.length_append, firstCount, nextCount]⟩

def callerFiniteState (s : Cpu) : Cpu := afterFiniteHeader (callerHeaderState s)

structure FinitePrefixFacts (fast : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  stack : (afterMask (callerFiniteState s)).regs.get .rsp = s.regs.get .rsp - 264#64
  pc : (afterMask (callerFiniteState s)).rip = base + 0x17e#64
  live : (afterMask (callerFiniteState s)).ms = none
  access : ProfileFiniteAccess fast (callerAuthority fast base s rights) (callerFiniteState s)
  checkpoint : BeforeOutput s (profileParserEntryState fast (afterMask (callerFiniteState s)))
  preMaskLive : (callerFiniteState s).ms = none
  input : (callerFiniteState s).regs.get .rbx = s.regs.get .rdi
  encoding : Crypto.BlsG1Uncompress.ARM64.readMemoryBytes
    (Crypto.X86_64.byteView (callerFiniteState s).mem) ((callerFiniteState s).regs.get .rbx) = callerEncoded s

theorem masked_parser_stage {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (pc : t.rip = base + 0x117#64) (live : t.ms = none)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (access : ProfileFiniteAccess fast rights t) :
    (afterMask t).regs.get .rsp = s.regs.get .rsp - 264#64 ∧
      (afterMask t).rip = base + 0x17e#64 ∧ (afterMask t).ms = none := by
  have copied := copy_encoding t live access.source access.dest access.apart
  have masked := clear_effect (afterEncoding t) copied.live
  refine ⟨?_, ?_, masked.2.2.1⟩
  · change (step clearFlags (afterEncoding t)).regs.get .rsp = _
    rw [masked.2.1, show (afterEncoding t).regs.get .rsp = _ from copied.stack, stack]
  ·
    change (step clearFlags (afterEncoding t)).rip = _
    rw [masked.1, show (afterEncoding t).rip = _ from copied.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl

theorem caller_header_pointers (s : Cpu) (live : s.ms = none) :
    (callerHeaderState s).regs.get .rbx = s.regs.get .rdi ∧
      (callerHeaderState s).regs.get .rbp = s.regs.get .rsi := by
  have c := capture_effect s live
  have h := read_header (execute capture s) c.live
  change (step readHeader (execute capture s)).regs.get .rbx = _ ∧
    (step readHeader (execute capture s)).regs.get .rbp = _
  rw [h.registers]
  simp [Regs.get_set_ne, c.input, c.output]

theorem caller_encoding_preserved {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu} {events}
    (resources : CallerResources fast base rights s)
    (path : LinkedReplay (completeFamily fast base) (callerAuthority fast base s rights) s events t) :
    Crypto.BlsG1Uncompress.ARM64.readMemoryBytes (Crypto.X86_64.byteView t.mem) (s.regs.get .rdi) =
      callerEncoded s := by
  apply Vector.ext
  intro i fits
  simp only [callerEncoded, Crypto.BlsG1Uncompress.ARM64.readMemoryBytes,
    Vector.getElem_ofFn, Crypto.X86_64.byteView_read]
  rw [path.keeps_unwritable _ (caller_read_input resources i fits).2.2]

theorem caller_mask_before_output {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (res : CallerResources fast base rights s) (start : BeforeOutput s t)
    (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (live : t.ms = none) (access : ProfileFiniteAccess fast (callerAuthority fast base s rights) t) :
    BeforeOutput s (afterMask t) := by
  let c := afterEncoding t
  have copied : EncodingCopied t c :=
    copy_encoding t live access.source access.dest access.apart
  have clear := clear_effect c copied.live
  have addr : maskedArea c = maskedArea t := by unfold maskedArea; rw [copied.stack]
  have geom : Crypto.BlsFp12Conjugate.copiedRegion (maskedArea t) 6 = regionSlice (callerFrame s) 1248 48 :=
    (parser_stage_geometry stack).1
  have first : BeforeOutput s c := start.advance copied.output copied.header (fun p safe => by
    rw [← Crypto.X86_64.byteView_read, ← Crypto.X86_64.byteView_read, copied.memory]
    unfold Arm64.Memory.read8
    rw [Crypto.BlsFp12Conjugate.copied_outside _ _ _ _ access.dest p
      (fun h => safe (caller_local_slice res 1248 48 (by decide) _ (geom ▸ h)))])
  change BeforeOutput s (step clearFlags c)
  apply first.advance
  · rw [clear.2.1]
  · rw [clear.2.1]
  · intro p safe
    rw [clear.2.2.2, addr]
    apply Crypto.X86_64.MemoryEffect.frame (.write .b (maskedArea t) _)
    rintro ⟨j, fits, rfl⟩
    apply safe
    apply caller_local_slice res 1248 48 (by decide)
    rw [← geom]
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ access.dest j
      (by change j < 1 at fits; change j < 48; omega)

theorem caller_parser_entry_before_output {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    (res : CallerResources fast base rights s) (state : BeforeOutput s t)
    (pc : t.rip = base + 0x17e#64) (stack : t.regs.get .rsp = s.regs.get .rsp - 264#64)
    (live : t.ms = none) : BeforeOutput s (profileParserEntryState fast t) := by
  cases fast
  · have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpFromBytes.Standard.x86Instructions := by decide +kernel
    have h := ((caller_code_authority res (parserWrapperImage false)).code 0 nonempty).1
    change canonical (standardParseAt base + 0#64) = true at h
    have target : canonical (standardParseAt base) = true := by simpa only [BitVec.add_zero] using h
    change BeforeOutput s (standardParserEntryState t)
    obtain ⟨_, _, _, _, _, o, hdr, mem, _⟩ := standard_parser_entry_effect t pc live target
    exact state.advance o hdr (fun p safe => by rw [mem]; exact caller_local_link res stack _ _ p safe)
  · have nonempty : 0 < Crypto.Keccak256.byteLength Crypto.BlsFpFromBytes.StandardAccelerated.x86Instructions := by decide +kernel
    have h := ((caller_code_authority res (parserWrapperImage true)).code 0 nonempty).1
    change canonical (adxParseAt base + 0#64) = true at h
    have target : canonical (adxParseAt base) = true := by simpa only [BitVec.add_zero] using h
    change BeforeOutput s (adxParserEntryState t)
    obtain ⟨_, _, _, _, _, o, hdr, mem, _⟩ := adx_parser_entry_effect t pc live target
    exact state.advance o hdr (fun p safe => by rw [mem]; exact caller_local_link res stack _ _ p safe)


theorem caller_finite_prefix_paired {fast : Bool} {base : Val} {rightsA rightsB : Authority} {a b : Cpu}
    (left : CallerResources fast base rightsA a) (right : CallerResources fast base rightsB b)
    (stack : a.regs.get .rsp = b.regs.get .rsp) (input : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64) :
    let x := profileParserEntryState fast (afterMask (callerFiniteState a))
    let y := profileParserEntryState fast (afterMask (callerFiniteState b))
    ∃ events, LinkedReplay (completeFamily fast base) (callerAuthority fast base a rightsA) a events x ∧
      LinkedReplay (completeFamily fast base) (callerAuthority fast base b rightsB) b events y ∧
      FinitePrefixFacts fast base rightsA a ∧ FinitePrefixFacts fast base rightsB b ∧ events.length ≤ 100 := by
  obtain ⟨head, prefixA, prefixB, publicHead, headA, headB, liveA, liveB, prefixCount⟩ :=
    paired_caller_header left right stack input header
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  obtain ⟨route, branchA, branchB, pcA, pcB, regsA, regsB, stillA, stillB, memA, memB, dispatchCount⟩ :=
    profile_finite_header_dispatch_paired fast (callerHeaderState a) (callerHeaderState b)
      headA headB publicHead compressed finite
      (prefixA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
      (prefixB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
      codeA codeB liveA liveB (caller_wrapper_target left 0x3ea (by cases fast <;> decide +kernel))
      (caller_wrapper_target left 0x117 (by cases fast <;> decide +kernel))
  have pathA := prefixA.append (wrapper_in_complete branchA)
  have pathB := prefixB.append (wrapper_in_complete branchB)
  have spA : (callerFiniteState a).regs.get .rsp = a.regs.get .rsp - 264#64 := by
    unfold callerFiniteState; rw [regsA]; exact (caller_header_frame a left.live).1
  have spB : (callerFiniteState b).regs.get .rsp = b.regs.get .rsp - 264#64 := by
    unfold callerFiniteState; rw [regsB]; exact (caller_header_frame b right.live).1
  have ptrA : (callerFiniteState a).regs.get .rbx = a.regs.get .rdi := by
    unfold callerFiniteState; rw [regsA]; exact (caller_header_pointers a left.live).1
  have ptrB : (callerFiniteState b).regs.get .rbx = b.regs.get .rdi := by
    unfold callerFiniteState; rw [regsB]; exact (caller_header_pointers b right.live).1
  have accessA := caller_finite_access left pcA stillA spA ptrA
  have accessB := caller_finite_access right pcB stillB spB ptrB
  obtain ⟨calls, enterA, enterB, _, callCount⟩ := profile_finite_call_paired fast (callerFiniteState a) (callerFiniteState b)
    pcA pcB (ptrA.trans (input.trans ptrB.symm)) (by rw [spA, spB, stack])
    (pathA.keeps_code ⟨codeA.code, codeA.separate⟩ imageA)
    (pathB.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB stillA stillB accessA accessB
  obtain ⟨spA', posA, activeA⟩ := masked_parser_stage pcA stillA spA accessA
  obtain ⟨spB', posB, activeB⟩ := masked_parser_stage pcB stillB spB accessB
  have beforeA : BeforeOutput a (callerFiniteState a) := (caller_header_before_output left).advance
    (congrArg (fun regs => regs.get .rbp) regsA) (congrArg (fun regs => regs.get .r12) regsA)
    (fun p _ => congrArg (fun mem => mem.read p) memA)
  have beforeB : BeforeOutput b (callerFiniteState b) := (caller_header_before_output right).advance
    (congrArg (fun regs => regs.get .rbp) regsB) (congrArg (fun regs => regs.get .r12) regsB)
    (fun p _ => congrArg (fun mem => mem.read p) memB)
  have checkpointA := caller_parser_entry_before_output left
    (caller_mask_before_output left beforeA spA stillA accessA) posA spA' activeA
  have checkpointB := caller_parser_entry_before_output right
    (caller_mask_before_output right beforeB spB stillB accessB) posB spB' activeB
  exact ⟨_, pathA.append (wrapper_in_complete enterA), pathB.append (wrapper_in_complete enterB),
    ⟨spA', posA, activeA, accessA, checkpointA, stillA, ptrA, by rw [ptrA]; exact caller_encoding_preserved left pathA⟩,
    ⟨spB', posB, activeB, accessB, checkpointB, stillB, ptrB, by rw [ptrB]; exact caller_encoding_preserved right pathB⟩,
    by simp only [List.length_append, prefixCount, dispatchCount, callCount]; decide +kernel⟩

end Crypto.BlsG1Uncompress.X86_64
