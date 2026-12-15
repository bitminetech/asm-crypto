import Proofs.Secp256k1PointMul.X86Finish
import Proofs.Secp256k1PointAdd.X86Bounds
import Proofs.Secp256k1PointDouble.X86Bounds

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

def instructionBound : Nat := 256 * 32140 + 100

theorem parentTrace_length (ops : List Instr) (s : Cpu) : (parentTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op more ih => simp only [parentTrace, List.length_cons, ih]

theorem selectTrace_size (s : Cpu) (n : Nat) : (selectTrace s n).length = 9 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [selectTrace, List.length_append, ih, parentTrace_length, show select.length = 9 from by rw [select_exact]; rfl]
    omega

theorem selectRoundEvents_size (s : Cpu) : (selectRoundEvents s).length = 118 := by
  simp only [selectRoundEvents, List.length_append, parentTrace_length, selectTrace_size]
  decide +kernel

theorem CycleTranscript.bounded {base : Val} {a : Authority} {s t : Cpu} {events : List Event} {n : Nat}
    (path : CycleTranscript base a s t events n) : events.length ≤ 32140 := by
  obtain ⟨d, _, dLast, aLast, _, _, _, _, _, _, _, rfl⟩ := path.body
  have double := PointDouble.X86_64.invocation_bound (Child.double.entered s) dLast
  have add := PointAdd.X86_64.invocation_bound (Child.add.entered d) aLast
  simp only [List.length_append, Child.callerTrace, parentTrace_length,
    show Child.double.arguments.length = 2 from by rw [Child.arguments, argument_code.1]; rfl,
    show Child.add.arguments.length = 3 from by rw [Child.arguments, argument_code.2]; rfl,
    List.length_cons, List.length_nil, selectRoundEvents_size]
  change _ ≤ 16000 at double add
  omega

theorem Rounds.bounded {base : Val} {a : Authority} {s t : Cpu} {n : Nat} {events : List Event}
    (result : Rounds base a s t n events) : events.length ≤ n * 32140 := by
  induction result with
  | complete => decide
  | next current _ ih =>
    have size := current.bounded
    simp only [List.length_append, Nat.add_mul, Nat.one_mul]
    omega

theorem execute_native {base : Val} {a : Authority} {s : Cpu} (c : Invocation base a s) (p : Point)
    (initial : PointAdd.X86_64.pointAt s (input s).base = residues p) :
    ∃ mid rounds, LinkedReplay (family base) a s ((entryEvents s ++ rounds) ++ finishEvents mid) (returned mid) ∧
      Result s (returned mid) (reference (readLimbs (byteView s.mem) (exponent s).base).value p) ∧
      Rounds base a (entered s) mid 256 rounds ∧ LoopFrame (entered s) mid ∧
      mid.rip = base + 378#64 ∧ (stored mid).rip = base + 484#64 ∧
      (stored mid).regs.get .rsp = s.regs.get .rsp - 344#64 ∧ (stored mid).ms = none ∧ mid.ms = none := by
  obtain ⟨start, pc, index, refs, _⟩ := entered_boundary c
  obtain ⟨work, scalar, scalarEq⟩ := entered_work c
  have first : LoopState base a (entered s) (readLimbs (byteView s.mem) (exponent s).base).value p infinity 256 :=
    ⟨work, scalar, scalarEq, (entered_point c).trans initial, entered_infinity c, index, pc⟩
  obtain ⟨mid, trace, run, ready, frame, rounds⟩ := execute_rounds first (by decide)
  have target := frame.regs.output.trans refs.output
  have readyPC : mid.rip = base + 378#64 := ready.pc
  have tail := finish c start run frame ready.work _ ready.current readyPC target (saved_before_rounds c)
  exact ⟨mid, trace, (start.path.append run).append tail.1, tail.2.1, rounds, frame, readyPC, tail.2.2.1, tail.2.2.2.1, tail.2.2.2.2, ready.work.live⟩

theorem native_bound {base : Val} {a : Authority} {s t : Cpu} {events}
    (path : Rounds base a (entered s) t 256 events) :
    ((entryEvents s ++ events) ++ finishEvents t).length ≤ instructionBound := by
  have bound := path.bounded
  have entry : (entryEvents s).length ≤ 60 := by
    simp only [entryEvents, zeroZEvents, oneYEvents, zeroXEvents, copiedEvents, pointedEvents,
      List.length_append, parentTrace_length]
    decide +kernel
  have finish : (finishEvents t).length ≤ 40 := by
    simp only [finishEvents, List.length_append, parentTrace_length]
    decide +kernel
  simp only [instructionBound, List.length_append]
  omega

end Crypto.Secp256k1.PointMul.X86_64
