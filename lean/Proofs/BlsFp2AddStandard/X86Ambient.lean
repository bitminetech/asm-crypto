import Proofs.BlsFp2AddStandard.X86ABI

namespace Crypto.BlsFp2AddStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.P256.ModAdd.X86_64 (Replay)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFpAdd.X86_64.Standard (fullCode fieldRegion)
open Crypto.BlsFp2Add.X86_64 (args)
open EthLib.Base.ByteOrder (ofLE)

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

abbrev Call.Environment {sha : Bool} {base : Val} (c : Call sha base) :=
  Crypto.X86_64.Environment (scope sha base c.cpu)

def coefficientValues (s : Cpu) (r : Region) : Nat × Nat :=
  ((memoryWords s (lane r false).base).value, (memoryWords s (lane r true).base).value)

def expectedDecode (s : Cpu) :=
  let a := resultWords s (left s)
  let b := resultWords s (right s)
  (decodeCoefficient (ofLE a.c0) + decodeCoefficient (ofLE b.c0),
   decodeCoefficient (ofLE a.c1) + decodeCoefficient (ofLE b.c1))

structure VerifiedResult {sha : Bool} {base : Val} (c : Call sha base) (out : Cpu) : Prop where
  value : coefficientValues out (dst c.cpu) = ethlibReference (resultWords c.cpu (left c.cpu)) (resultWords c.cpu (right c.cpu))
  decoded : decode (coefficientValues out (dst c.cpu)) = expectedDecode c.cpu
  canonical : ∀ hi, (memoryWords out (lane (dst c.cpu) hi).base).value < modulus
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (scope sha base c.cpu).protected p → ¬(scope sha base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

def stepCount : Nat := enter.length + 1 + fullCode.length + (args true).length + 1 + fullCode.length + leave.length

def events {sha : Bool} {base : Val} (c : Call sha base)
    (head low middle high tail : List Event) : List Event :=
  (((((head ++ [callEvent sha false (entered c.cpu)]) ++ low) ++ middle) ++
    [callEvent sha true (upperPrep sha base c.cpu)]) ++ high) ++ tail

private theorem replay_length {code : List (Array UInt8)} {base : Val} {a : Authority} {s t : Cpu}
    {ops : List Instr} {events : List Event} (r : Replay code base a s ops events t) :
    events.length = ops.length := by
  induction r <;> simp_all

theorem Run.event_count {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) : (events c head low middle high tail).length = stepCount := by
  simp [events, stepCount, replay_length r.entryReplay, replay_length r.lowReplay, replay_length r.upperReplay,
    replay_length r.highReplay, replay_length r.tailReplay] <;> omega

private theorem widen {sha : Bool} {base : Val} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : LinkedSchedule (family sha base) a env tick s trace t) :
    LinkedSchedule (family sha base) b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

theorem Run.schedule {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) (env : c.Environment) :
    ∃ m,
      LinkedSchedule (family sha base) c.authority env 0 c.cpu (events c head low middle high tail)
        {native sha base c.cpu with mem := m} ∧
      KeepsBorrowed (scope sha base c.cpu) (native sha base c.cpu).mem.read m.read ∧
      ∀ e ∈ events c head low middle high tail, CallAccess (scope sha base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have full := r.before_tail.append r.tail
  have code (im : ImageId) : ∀ j < Crypto.Keccak256.byteLength ((family sha base).bytes im),
      (scope sha base c.cpu).protected ((family sha base).address im + BitVec.ofNat 64 j) := by
    intro j fit
    exact (clipped_scoped c).exec _ ((loaded_authority c im).code j fit).2
  obtain ⟨m, scheduled, held⟩ := full.scheduled env (clipped_scoped c) code 0 c.cpu.mem (fun _ _ => rfl)
  have same : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [same] at scheduled
  exact ⟨m, widen (clipped_subset c) scheduled, held, full.borrowed_accesses (clipped_scoped c)⟩

attribute [local irreducible] highDone lowDone

theorem Run.verified_result {sha : Bool} {base : Val} {c : Call sha base} {head low middle high tail : List Event}
    (r : Run c head low middle high tail) (m : Mem)
    (held : KeepsBorrowed (scope sha base c.cpu) (native sha base c.cpu).mem.read m.read) :
    VerifiedResult c {native sha base c.cpu with mem := m} := by
  let serial := native sha base c.cpu
  let out : Cpu := {serial with mem := m}
  have full := r.before_tail.append r.tail
  have data hi : memoryWords out (lane (dst c.cpu) hi).base = memoryWords serial (lane (dst c.cpu) hi).base := by
    apply words_same _ _ _ rfl (lane_valid rfl c.dstExtent hi)
    intro p member
    exact held p (.inr (.inr (lane_member rfl c.dstExtent member)))
  have same : coefficientValues out (dst c.cpu) = coefficientValues serial (dst c.cpu) := by
    unfold coefficientValues
    rw [data false, data true]
  have value := same.trans r.coefficients
  have canonical (region : Region) (bounds : ∀ hi, (memoryWords c.cpu (lane region hi).base).value < modulus) :
      ofLE (resultWords c.cpu region).c0 < modulus ∧ ofLE (resultWords c.cpu region).c1 < modulus := by
    exact ⟨by rw [resultWords, Crypto.BlsFpNeg.ofLE_words]; exact bounds false,
      by rw [resultWords, Crypto.BlsFpNeg.ofLE_words]; exact bounds true⟩
  obtain ⟨a0, a1⟩ := canonical _ c.canonicalLeft
  obtain ⟨b0, b1⟩ := canonical _ c.canonicalRight
  have sp := (child_return r.highReady r.highResult).2
  refine ⟨value, ?_, ?_, ?_, ?_, ?_, r.highResult.live, r.saved, full.keeps_platform, ?_⟩
  · change decode (coefficientValues out (dst c.cpu)) = _
    rw [value]
    exact decoded_ethlib_agreement _ _ a0 a1 b0 b1
  · intro hi
    change (memoryWords out (lane (dst c.cpu) hi).base).value < modulus
    unfold coefficientValues at value
    rw [ethlib_agreement _ _ a0 a1 b0 b1] at value
    cases hi
    · rw [Prod.mk.inj value |>.1]
      exact Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
    · rw [Prod.mk.inj value |>.2]
      exact Nat.mod_lt _ Crypto.BlsFpNeg.modulus_positive
  · change (returned (highDone sha base c.cpu)).regs.get .rax = _
    rw [tail_status]
    exact r.highResult.status
  · change (returned (highDone sha base c.cpu)).regs.get .rsp = _
    rw [leave_stack, sp]
    bv_omega
  · change (returned (highDone sha base c.cpu)).rip = _
    rw [tail_return]
    exact return_word c r.before_tail sp
  · intro p owned outside
    exact (held p owned).trans (full.keeps_unwritable p (fun grant => outside grant.2))

end Crypto.BlsFp2AddStandard.X86_64
