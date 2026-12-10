import Proofs.BlsG1Uncompress.X86CallerInfinityFinish
import Proofs.BlsG1Uncompress.X86CallerFiniteSuccess

set_option maxRecDepth 24000
set_option maxHeartbeats 4500000
namespace Crypto.BlsG1Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsFpNeg (modulus)

structure CallerPublic (a b : Cpu) : Prop where
  stack : a.regs.get .rsp = b.regs.get .rsp
  input : a.regs.get .rdi = b.regs.get .rdi
  output : a.regs.get .rsi = b.regs.get .rsi
  bytes : callerEncoded a = callerEncoded b

structure CallerResult (s out : Cpu) : Prop where
  abi : CallerABI s out
  value : match Crypto.BlsG1Uncompress.reference (callerEncoded s) with
    | none => out.regs.get .rax = 10#64 ∧ ∀ p, (callerOutput s).Contains p → out.mem.read p = s.mem.read p
    | some point => out.regs.get .rax = 0#64 ∧ callerPoint s out = point

structure ScheduledCall (fast : Bool) (base : Val) (rights : Authority) (s : Cpu)
    (env : Environment (callerScope fast base s)) (events : List Event) (t : Cpu) : Prop where
  run : LinkedSchedule (completeFamily fast base) rights env 0 s events t
  result : CallerResult s t
  readonly : ∀ p, (callerScope fast base s).shared p → t.mem.read p = s.mem.read p
  platform : platformState t = platformState s
  access : ∀ e ∈ events, CallAccess (callerScope fast base s) (ReportedAccess e.1 e.2.1 e.2.2)

private theorem ScheduledSuccess.call {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    {env : Environment (callerScope fast base s)} {events : List Event}
    (h : ScheduledSuccess fast base rights s env events t) : ScheduledCall fast base rights s env events t := by
  refine ⟨h.run, ⟨h.abi, ?_⟩, h.readonly, h.platform, h.access⟩
  rw [h.reference]
  exact ⟨h.status, rfl⟩

private theorem ScheduledRejection.call {fast : Bool} {base : Val} {rights : Authority} {s t : Cpu}
    {env : Environment (callerScope fast base s)} {events : List Event}
    (h : ScheduledRejection fast base rights s env events t)
    (ref : Crypto.BlsG1Uncompress.reference (callerEncoded s) = none) :
    ScheduledCall fast base rights s env events t := by
  refine ⟨h.run, ⟨h.abi, ?_⟩, h.readonly, h.platform, h.access⟩
  rw [ref]
  exact ⟨h.status, h.rollback⟩

theorem caller_public_header {a b : Cpu} (h : CallerPublic a b) :
    a.mem.readSize .b (a.regs.get .rdi) = b.mem.readSize .b (b.regs.get .rdi) := by
  have byte := congrArg (fun v : Crypto.BlsFpNeg.FieldElement => v[0].toBitVec) h.bytes
  simp only [callerEncoded, ARM64.readMemoryBytes, Vector.getElem_ofFn, UInt8.toBitVec_ofBitVec,
    show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, Crypto.X86_64.byteView_read] at byte
  simp [Mem.readSize, Size.bytes, Mem.readN, byte]

private theorem bad_infinity_header {fast : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (res : CallerResources fast base rights s)
    (compress : (callerHeaderState s).regs.get .r12 &&& 128#64 ≠ 0#64)
    (inf : (callerHeaderState s).regs.get .r12 &&& 64#64 ≠ 0#64)
    (bad : (callerHeaderState s).regs.get .r12 ≠ 192#64) :
    Crypto.BlsG1Uncompress.reference (callerEncoded s) = none := by
  have infByte : (callerEncoded s)[0] &&& 0x40 ≠ 0 := by
    rw [caller_header_octet res] at inf
    intro h
    have bit := congrArg UInt8.toBitVec h
    rw [UInt8.toBitVec_and] at bit
    change _ &&& 64#8 = 0#8 at bit
    have widen (x : BitVec 8) (eq : x &&& 64#8 = 0#8) : x.zeroExtend 64 &&& 64#64 = 0#64 := by
      have all : ∀ i : Fin 256, let b : BitVec 8 := ⟨i⟩;
          b &&& 64#8 = 0#8 → b.zeroExtend 64 &&& 64#64 = 0#64 := by decide +kernel
      exact all x.toFin eq
    exact inf (widen _ bit)
  have head : (callerEncoded s)[0] ≠ 0xc0 := by
    intro eq
    apply bad
    rw [caller_header_octet res, eq]
    rfl
  rw [← Crypto.BlsG1Uncompress.schedule_eq_reference,
    Crypto.BlsG1Uncompress.schedule_infinity _ (caller_compression_bit res compress) infByte]
  simp [head]

def instructionBound : Nat := 600000

theorem caller_all_bounded {fast : Bool} {base : Val} {ra rb : Authority} {a b : Cpu}
    (left : CallerResources fast base ra a) (right : CallerResources fast base rb b) (same : CallerPublic a b)
    (envA : Environment (callerScope fast base a)) (envB : Environment (callerScope fast base b)) :
    ∃ es x y, ScheduledCall fast base ra a envA es x ∧ ScheduledCall fast base rb b envB es y ∧ es.length ≤ instructionBound := by
  unfold instructionBound
  have header := caller_public_header same
  have headEq : (callerHeaderState a).regs.get .r12 = (callerHeaderState b).regs.get .r12 := by
    rw [caller_header_word left, caller_header_word right, header]
  have reject {events x y} (fa : ScheduledRejection fast base ra a envA events x)
      (fb : ScheduledRejection fast base rb b envB events y)
      (count : events.length ≤ 600000) (ref : Crypto.BlsG1Uncompress.reference (callerEncoded a) = none) :
      ∃ es x y, ScheduledCall fast base ra a envA es x ∧ ScheduledCall fast base rb b envB es y ∧ es.length ≤ 600000 :=
    ⟨events, x, y, fa.call ref, fb.call (same.bytes ▸ ref), count⟩
  by_cases plain : (callerHeaderState a).regs.get .r12 &&& 128#64 = 0#64
  · obtain ⟨_, _, _, fa, fb, count⟩ := paired_caller_bad_compressed fast a b left right same.stack same.input header plain envA envB
    exact reject fa fb (by omega) (caller_uncompressed_reference left plain)
  by_cases finite : (callerHeaderState a).regs.get .r12 &&& 64#64 = 0#64
  · by_cases valid : Crypto.BlsFpFromBytes.inputValue (maskedCallerEncoded a) < modulus
    · cases root : callerRoot a with
      | none =>
        obtain ⟨_, _, _, fa, fb, count⟩ := caller_root_failure_paired left right same.stack same.input header same.bytes
          plain finite valid root envA envB
        apply reject fa fb (by omega)
        rw [caller_finite_reference left plain finite, caller_parsed_bytes valid, Option.bind_some, caller_rhs_reference]
        change (callerRoot a).map _ = _
        rw [root]; rfl
      | some n =>
        obtain ⟨events, x, y, fa, fb, count⟩ := caller_finite_success_paired left right same.stack same.input same.output
          header same.bytes plain finite valid root envA envB
        exact ⟨events, x, y, fa.call, fb.call, by omega⟩
    · obtain ⟨_, _, _, fa, fb, count⟩ := caller_parse_failure_paired left right same.stack same.input header same.bytes
        plain finite valid envA envB
      apply reject fa fb (by omega)
      rw [caller_finite_reference left plain finite, Crypto.BlsFpFromBytes.reference_invalid _ (Nat.le_of_not_gt valid)]
      rfl
  by_cases head : (callerHeaderState a).regs.get .r12 = 192#64
  · have headA : (a.mem.readSize .b (a.regs.get .rdi)) &&& 255#64 = 192#64 := by
      rw [← caller_header_word left, head]; decide
    have headB : (b.mem.readSize .b (b.regs.get .rdi)) &&& 255#64 = 192#64 := header ▸ headA
    obtain ⟨_, pa, pb, fa, fb, pcA, pcB, prefixCount⟩ :=
      caller_infinity_scan_paired left right same.stack same.input header same.bytes plain finite head
    by_cases tail : callerTailValid a = true
    · have tailB : callerTailValid b = true := by unfold callerTailValid at *; rwa [← same.bytes]
      simp only [tail, if_true] at pcA pcB
      obtain ⟨events, x, y, xa, xb, count⟩ := caller_infinity_finish_paired left right pa pb fa fb pcA pcB
        same.stack same.output headA headB tail tailB envA envB
      exact ⟨events, x, y, xa.call, xb.call, by omega⟩
    · simp only [tail, if_false] at pcA pcB
      obtain ⟨_, _, _, xa, xb, count⟩ := caller_reject_paired left right pa pb pcA pcB fa.live fb.live fa.stack fb.stack
        same.stack fa.checkpoint fb.checkpoint envA envB
      exact reject xa xb (by omega) (invalid_infinity_reference a headA tail)
  · obtain ⟨_, pa, pb, fa, fb, pcA, pcB, prefixCount⟩ :=
      caller_infinity_header_paired left right same.stack same.input header plain finite
    simp only [head, if_false] at pcA pcB
    obtain ⟨_, _, _, xa, xb, count⟩ := caller_reject_paired left right pa pb pcA pcB fa.live fb.live fa.stack fb.stack
      same.stack fa.checkpoint fb.checkpoint envA envB
    exact reject xa xb (by omega) (bad_infinity_header left plain finite head)

end Crypto.BlsG1Uncompress.X86_64

