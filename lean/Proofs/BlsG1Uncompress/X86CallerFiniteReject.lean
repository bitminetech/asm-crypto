import Proofs.BlsG1Uncompress.X86CallerSaved
import Proofs.BlsG1Uncompress.X86CallerRoot

set_option maxRecDepth 24000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice_inside)

theorem caller_reject_paired {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu} {events}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (pa : LinkedReplay (completeFamily fast base) (callerAuthority fast base a ra) a events s)
    (pb : LinkedReplay (completeFamily fast base) (callerAuthority fast base b rb) b events t)
    (pcA : s.rip = base + 0x3ea#64) (pcB : t.rip = base + 0x3ea#64)
    (liveA : s.ms = none) (liveB : t.ms = none)
    (spA : s.regs.get .rsp = a.regs.get .rsp - 264#64)
    (spB : t.regs.get .rsp = b.regs.get .rsp - 264#64)
    (sameStack : a.regs.get .rsp = b.regs.get .rsp)
    (keepA : BeforeOutput a s) (keepB : BeforeOutput b t)
    (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ es x y, ScheduledRejection fast base ra a envA es x ∧ ScheduledRejection fast base rb b envB es y ∧
      es.length = events.length + 9 := by
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  have targetA := caller_return_target left pa spA
  have targetB := caller_return_target right pb spB
  obtain ⟨_, ea, eb, returnCount⟩ := profile_return_paired fast false s t pcA pcB
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA) (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB liveA liveB targetA targetB (by rw [spA, spB, sameStack])
    (return_grants _ false s liveA (caller_return_read left spA))
    (return_grants _ false t liveB (caller_return_read right spB))
  obtain ⟨abiA, statusA⟩ := caller_return_abi left pa spA liveA (before_output_saved_word left keepA) false
  obtain ⟨abiB, statusB⟩ := caller_return_abi right pb spB liveB (before_output_saved_word right keepB) false
  have reject {rights : Authority} {o u : Cpu} (res : CallerResources fast base rights o)
      (kept : BeforeOutput o u) (live : u.ms = none)
      (target : canonical (u.mem.readSize .q (u.regs.get .rsp + 216#64 + 48#64)) = true)
      (p : Val) (inside : (callerOutput o).Contains p) :
      (execute (ReturnLane false) u).mem.read p = o.mem.read p := by
    rw [(return_effect false u live target).2.2.2.1]
    have notStack : ¬(callerFrame o).Contains p := fun h => res.stackOutput _ ⟨h, inside⟩
    rw [kept.memory p (fun hit => notStack
      (regionSlice_inside _ 0 1320 (caller_frame_valid res) (by change _ ≤ 1368; decide) _ hit))]
    exact capture_outside_frame res p notStack
  obtain ⟨x, xa⟩ := schedule_rejection left (pa.append (wrapper_in_complete ea)) envA abiA statusA
    (reject left keepA liveA targetA)
  obtain ⟨y, yb⟩ := schedule_rejection right (pb.append (wrapper_in_complete eb)) envB abiB statusB
    (reject right keepB liveB targetB)
  exact ⟨_, x, y, xa, yb, by simp only [List.length_append, returnCount]⟩

theorem caller_parse_failure_paired {fast : Bool} {base : Val} {ra rb : Authority} {a b : Cpu}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (invalid : ¬Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < Crypto.BlsFpNeg.modulus)
    (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ es x y, ScheduledRejection fast base ra a envA es x ∧ ScheduledRejection fast base rb b envB es y ∧ es.length ≤ 10111 := by
  obtain ⟨s, t, _, pa, pb, fa, fb, count⟩ :=
    caller_parser_route_paired left right stackEq inputEq header encoded compressed finite
  have both : maskedCallerEncoded a = maskedCallerEncoded b := by unfold maskedCallerEncoded; rw [encoded]
  have fail (o u : Cpu) (f : ParserRouteFacts base o u)
      (same : maskedCallerEncoded o = maskedCallerEncoded a) : u.rip = base + 0x3ea#64 := by
    rw [f.pc, parserRouteOffset, same]
    unfold Crypto.BlsFpFromBytes.status
    rw [Crypto.BlsFpFromBytes.reference_invalid _ (Nat.le_of_not_gt invalid)]
    rfl
  obtain ⟨es, x, y, xa, yb, returnCount⟩ := caller_reject_paired left right pa pb (fail a s fa rfl) (fail b t fb both.symm)
    fa.live fb.live fa.stack fb.stack stackEq fa.checkpoint fb.checkpoint envA envB
  exact ⟨es, x, y, xa, yb, by omega⟩

theorem caller_root_failure_paired {fast : Bool} {base : Val} {ra rb : Authority} {a b : Cpu}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b)
    (stackEq : a.regs.get .rsp = b.regs.get .rsp) (inputEq : a.regs.get .rdi = b.regs.get .rdi)
    (header : a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi))
    (encoded : callerEncoded a = callerEncoded b)
    (compressed : (callerHeaderState a).regs.get .r12 &&& 128#64 ≠ 0#64)
    (finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64)
    (valid : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < Crypto.BlsFpNeg.modulus)
    (failure : callerRoot a = none)
    (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ es x y, ScheduledRejection fast base ra a envA es x ∧ ScheduledRejection fast base rb b envB es y ∧ es.length ≤ 552513 := by
  obtain ⟨s, t, _, pa, pb, fa, fb, count⟩ :=
    caller_root_paired left right stackEq inputEq header encoded compressed finite valid
  obtain ⟨imageA, codeA⟩ := caller_wrapper_code left
  obtain ⟨imageB, codeB⟩ := caller_wrapper_code right
  obtain ⟨_, ea, eb, sa, sb, statusCount⟩ := status_paired fast .sqrt s t fa.pc fb.pc fa.live fb.live
    (pa.keeps_code ⟨codeA.code, codeA.separate⟩ imageA) (pb.keeps_code ⟨codeB.code, codeB.separate⟩ imageB)
    codeA codeB (caller_wrapper_target left 0x3ea (by cases fast <;> decide +kernel))
  have same : callerRoot a = callerRoot b := by unfold callerRoot callerX maskedCallerEncoded; rw [encoded]
  have result {o u v : Cpu} (f : CallerRootFacts base o u) (edge : Routed .sqrt u v)
      (fail : callerRoot o = none) :
      v.rip = base + 0x3ea#64 ∧ v.regs.get .rsp = o.regs.get .rsp - 264#64 ∧ BeforeOutput o v := by
    refine ⟨?_, by rw [edge.registers, f.stack], ?_⟩
    · rw [edge.pc, f.pc, f.status, fail]
      simp [Crypto.BlsFpSqrt.status, StatusSite.displacement, BitVec.add_assoc]
    · exact f.checkpoint.advance (by rw [edge.registers]) (by rw [edge.registers])
        (fun _ _ => by rw [edge.memory])
  obtain ⟨pA, stA, ka⟩ := result fa sa failure
  obtain ⟨pB, stB, kb⟩ := result fb sb (same.symm.trans failure)
  obtain ⟨es, x, y, xa, yb, returnCount⟩ := caller_reject_paired left right (pa.append (wrapper_in_complete ea)) (pb.append (wrapper_in_complete eb))
    pA pB sa.live sb.live stA stB stackEq ka kb envA envB
  exact ⟨es, x, y, xa, yb, by simp only [List.length_append] at returnCount; omega⟩

end Crypto.BlsG1Uncompress.X86_64

