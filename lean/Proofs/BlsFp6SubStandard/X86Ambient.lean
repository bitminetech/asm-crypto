import Proofs.BlsFp6SubStandard.X86ABI

namespace Crypto.BlsFp6SubStandard.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event ReportedAccess savedReg platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)
open Crypto.BlsFp6Sub (Coefficients)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2SubStandard.X86_64 (entered returned resultWords coefficientValues words_same tail_return tail_memory)
open Crypto.HMACSHA256 (regionSlice_inside)

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

abbrev Call.Environment {sha : Bool} {base : Val} (c : Call sha base) :=
  Crypto.X86_64.Environment (scope sha base c.cpu)

structure VerifiedResult {sha : Bool} {base : Val} (c : Call sha base) (out : Cpu) : Prop where
  value : (coefficients out (dst c.cpu)).values =
    ethlibReference (coefficients c.cpu (left c.cpu)).bytes (coefficients c.cpu (right c.cpu)).bytes
  decoded : decode (coefficients out (dst c.cpu)).values =
    ((decoded (coefficients c.cpu (left c.cpu))).1 - (decoded (coefficients c.cpu (right c.cpu))).1,
      (decoded (coefficients c.cpu (left c.cpu))).2.1 - (decoded (coefficients c.cpu (right c.cpu))).2.1,
      (decoded (coefficients c.cpu (left c.cpu))).2.2 - (decoded (coefficients c.cpu (right c.cpu))).2.2)
  canonical : (coefficients out (dst c.cpu)).canonical
  status : out.regs.get .rax = 0#64
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  returns : out.rip = c.cpu.mem.readSize .q (outerLink c.cpu).base
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  unchanged : ∀ p, (scope sha base c.cpu).protected p → ¬(scope sha base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem widen_schedule {sha : Bool} {base : Val} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : LinkedSchedule (family sha base) a env tick s trace t) :
    LinkedSchedule (family sha base) b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

theorem Run.schedule {sha : Bool} {base : Val} {c : Call sha base} (r : Run c)
    (full : LinkedReplay (family sha base) (clipped c) c.cpu r.trace (returned r.high.out))
    (env : c.Environment) :
    ∃ m, LinkedSchedule (family sha base) c.authority env 0 c.cpu r.trace
        {returned r.high.out with mem := m} ∧
      KeepsBorrowed (scope sha base c.cpu) (returned r.high.out).mem.read m.read ∧
      ∀ e ∈ r.trace, CallAccess (scope sha base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have code (im : ImageId) : ∀ j < Crypto.Keccak256.byteLength ((family sha base).bytes im),
      (scope sha base c.cpu).protected ((family sha base).address im + BitVec.ofNat 64 j) := by
    intro j fit
    exact (clipped_scoped c).exec _ ((loaded_authority c im).code j fit).2
  obtain ⟨m, scheduled, held⟩ := full.scheduled env (clipped_scoped c) code 0 c.cpu.mem (fun _ _ => rfl)
  have same : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [same] at scheduled
  exact ⟨m, widen_schedule (clipped_subset c) scheduled, held, full.borrowed_accesses (clipped_scoped c)⟩

attribute [local irreducible] Stage.out

private theorem read_pair {sha : Bool} {base : Val} {c : Call sha base} {s t : Cpu} (i : Fin 3)
    (holds : ∀ p, (lane (dst c.cpu) i).Contains p → s.mem.read p = t.mem.read p) :
    coefficientValues s (lane (dst c.cpu) i) = coefficientValues t (lane (dst c.cpu) i) := by
  have words (hi : Bool) : memoryWords s (Crypto.BlsFp2SubStandard.X86_64.lane (lane (dst c.cpu) i) hi).base =
      memoryWords t (Crypto.BlsFp2SubStandard.X86_64.lane (lane (dst c.cpu) i) hi).base := by
    apply words_same _ _ _ rfl
      (Crypto.BlsFp2SubStandard.X86_64.lane_valid rfl (lane_valid rfl c.dstExtent i) hi)
    intro p hit
    exact holds p (Crypto.BlsFp2SubStandard.X86_64.lane_member rfl (lane_valid rfl c.dstExtent i) hit)
  unfold coefficientValues
  rw [words false, words true]

theorem Run.output {sha : Bool} {base : Val} {c : Call sha base} (r : Run c) (m : Mem)
    (held : KeepsBorrowed (scope sha base c.cpu) (returned r.high.out).mem.read m.read) :
    (coefficients {returned r.high.out with mem := m} (dst c.cpu)).values =
      ethlibReference (coefficients c.cpu (left c.cpu)).bytes (coefficients c.cpu (right c.cpu)).bytes := by
  let out : Cpu := {returned r.high.out with mem := m}
  obtain ⟨_, path0, in0⟩ := r.lowInput
  obtain ⟨_, path1, in1⟩ := r.midInput
  obtain ⟨_, path2, in2⟩ := r.highInput
  have writes0 := r.low.value path0 r.lowReady in0
  have writes1 := r.mid.value path1 r.midReady in1
  have writes2 := r.high.value path2 r.highReady in2
  have p := r.low.pointers (invoke_pointers sha base 0 (entered_pointers c.cpu))
  have pos1 := cross_position 1 (by decide) (r.low.position r.lowReady).1 (r.low.position r.lowReady).2.1
    (r.low.position r.lowReady).2.2 p
  have q := r.mid.pointers (invoke_pointers sha base 1 (args_pointers 1 p))
  have pos2 := cross_position 2 (by decide) (r.mid.position r.midReady).1 (r.mid.position r.midReady).2.1
    (r.mid.position r.midReady).2.2 q
  have overlay (i : Fin 3) {p : Val} (hit : (lane (dst c.cpu) i).Contains p) :
      out.mem.read p = r.high.out.mem.read p :=
    held p (.inr (.inr (lane_member rfl c.dstExtent hit)))
  have notLink (i : Fin 3) {p : Val} (hit : (lane (dst c.cpu) i).Contains p) :
      ¬ (Crypto.HMACSHA256.regionSlice (frame c.cpu) 32 8).Contains p :=
    fun link => c.stackDst p ⟨regionSlice_inside _ 32 8 c.stackExtent (by change 40 ≤ 64; decide) p link,
      lane_member rfl c.dstExtent hit⟩
  have low : coefficientValues out (lane (dst c.cpu) 0) = coefficientValues r.low.out (lane (dst c.cpu) 0) := by
    apply read_pair (c := c)
    intro p hit
    exact (overlay 0 hit).trans ((stage_keeps_other r.high r.highReady (by decide) hit).trans
      ((invoke_memory pos2 (notLink 0 hit)).trans ((stage_keeps_other r.mid r.midReady (by decide) hit).trans
        (invoke_memory pos1 (notLink 0 hit)))))
  have mid : coefficientValues out (lane (dst c.cpu) 1) = coefficientValues r.mid.out (lane (dst c.cpu) 1) := by
    apply read_pair (c := c)
    intro p hit
    exact (overlay 1 hit).trans ((stage_keeps_other r.high r.highReady (by decide) hit).trans
      (invoke_memory pos2 (notLink 1 hit)))
  have high : coefficientValues out (lane (dst c.cpu) 2) = coefficientValues r.high.out (lane (dst c.cpu) 2) :=
    read_pair (c := c) 2 (fun _ hit => overlay 2 hit)
  change ((coefficientValues out (lane (dst c.cpu) 0)), (coefficientValues out (lane (dst c.cpu) 1)),
    (coefficientValues out (lane (dst c.cpu) 2))) = _
  rw [low, mid, high, writes0, writes1, writes2]
  rfl

theorem Run.verified_result {sha : Bool} {base : Val} {c : Call sha base} (r : Run c)
    (full : LinkedReplay (family sha base) (clipped c) c.cpu r.trace (returned r.high.out))
    (m : Mem) (held : KeepsBorrowed (scope sha base c.cpu) (returned r.high.out).mem.read m.read) :
    VerifiedResult c {returned r.high.out with mem := m} := by
  obtain ⟨_, before, _⟩ := r.highInput
  have state := r.state (before.append r.high.path)
  let a := coefficients c.cpu (left c.cpu)
  let b := coefficients c.cpu (right c.cpu)
  have ca : a.canonical := ⟨⟨c.canonicalLeft 0 false, c.canonicalLeft 0 true⟩,
    ⟨c.canonicalLeft 1 false, c.canonicalLeft 1 true⟩, ⟨c.canonicalLeft 2 false, c.canonicalLeft 2 true⟩⟩
  have cb : b.canonical := ⟨⟨c.canonicalRight 0 false, c.canonicalRight 0 true⟩,
    ⟨c.canonicalRight 1 false, c.canonicalRight 1 true⟩, ⟨c.canonicalRight 2 false, c.canonicalRight 2 true⟩⟩
  have arithmetic := r.output m held
  refine ⟨arithmetic, ?_, output_canonical ca cb arithmetic, state.2.2.2, state.2.2.1, state.2.1,
    state.1, r.saved, ?_, ?_⟩
  · rw [arithmetic]
    exact decoded_ethlib_agreement a b ca cb
  · exact full.keeps_platform
  · intro p own outside
    exact (held p own).trans (full.keeps_unwritable p (fun h => outside h.2))

end Crypto.BlsFp6SubStandard.X86_64
