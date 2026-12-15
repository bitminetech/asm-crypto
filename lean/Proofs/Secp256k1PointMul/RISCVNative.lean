import Proofs.Secp256k1PointMul.RISCVFinish
import Proofs.Secp256k1PointMul.RISCVRoundTrace
import Proofs.Secp256k1PointAdd.RISCVBounds
import Proofs.Secp256k1PointDouble.RISCVBounds

namespace Crypto.Secp256k1.PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.BlsFp6Mul.RISCV64 (view)

set_option maxRecDepth 20000
set_option maxHeartbeats 8500000

def instructionBound : Nat := 256 * 32140 + 100

theorem observations_length (ops : List Op) (s : CPU) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons op more ih => simp only [observations, List.length_cons, ih]

theorem selectTrace_size (s : CPU) (n : Nat) : (selectTrace s n).length = 10 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [selectTrace, List.length_append, ih, observations_length, show select.length = 10 from rfl]
    omega

theorem selectRoundEvents_size (s : CPU) : (selectRoundEvents s).length = 130 := by
  simp only [selectRoundEvents, List.length_append, observations_length, selectTrace_size]
  rfl

theorem CycleTranscript.bounded {base : Addr} {s t : CPU} {events : List (List Access)} {n : Nat}
    (path : CycleTranscript base s t events n) : events.length ≤ 32140 := by
  obtain ⟨d, a, dLast, aLast, _, _, _, _, _, _, _, rfl⟩ := path.parts
  have double := PointDouble.RISCV64.invocation_bound
    (view (PointDouble.RISCV64.borrowScope (doubleBase base) (Child.double.entered s)) (Child.double.entered s)) dLast
  have add := PointAdd.RISCV64.invocation_bound
    (view (PointAdd.RISCV64.borrowScope (addBase base) (Child.add.entered d)) (Child.add.entered d)) aLast
  simp only [List.length_append, observations_length, show Child.double.prefix.length = 3 from rfl,
    show Child.add.prefix.length = 4 from rfl, selectRoundEvents_size]
  change _ ≤ 16000 at double add
  omega

theorem Rounds.bounded {base : Addr} {s t : CPU} {n : Nat} {events : List (List Access)}
    (result : Rounds base s t n events) : events.length ≤ n * 32140 := by
  induction result with
  | complete => decide
  | next current _ ih =>
    have size := current.bounded
    simp only [List.length_append, Nat.add_mul, Nat.one_mul]
    omega

theorem execute_native {base : Addr} {s : CPU} (c : Invocation base s) (p : Point)
    (initial : PointAdd.RISCV64.pointAt s (input s).base = residues p) :
    ∃ mid rounds, Replay (imagesAt base) s ((entryEvents s ++ rounds) ++ finishEvents mid) (returned mid) ∧
      Result s (returned mid) (reference (readLimbs s.mem (exponent s).base).value p) ∧
      Rounds base (entered s) mid 256 rounds ∧ LoopFrame (entered s) mid ∧
      mid.pc = base + 242#64 ∧ (stored mid).pc = base + 314#64 ∧
      (stored mid).reg 2#5 = s.reg 2#5 - 400#64 := by
  obtain ⟨start, pc, index, refs, _⟩ := entered_boundary c
  obtain ⟨work, scalar, scalarEq⟩ := entered_work c
  have basePoint := (entered_point c).trans initial
  have inf := entered_infinity c
  have first : LoopState base (entered s) (readLimbs s.mem (exponent s).base).value p infinity 256 :=
    ⟨work, scalar, scalarEq, basePoint, inf, index, pc⟩
  obtain ⟨mid, trace, run, ready, frame, rounds⟩ := execute_rounds c.geometry first (by decide)
  have target := frame.regs.output.trans refs.output
  have tail := finish c start run frame ready.work _ ready.accumulatorRead (rounds.success (by decide)) ready.pc target (saved_before_rounds c)
  exact ⟨mid, trace, (start.path.append run).append tail.1, tail.2.1, rounds, frame, ready.pc, tail.2.2⟩

theorem native_bound {base : Addr} {s t : CPU} {events}
    (path : Rounds base (entered s) t 256 events) :
    ((entryEvents s ++ events) ++ finishEvents t).length ≤ 256 * 32140 + 100 := by
  have bound := path.bounded
  have entry : (entryEvents s).length = 59 := by
    simp only [entryEvents, zeroZEvents, oneYEvents, zeroXEvents, copiedEvents, pointedEvents,
      List.length_append, observations_length]
    rfl
  have finish : (finishEvents t).length = 39 := by
    simp only [finishEvents, List.length_append, observations_length]
    rfl
  simp only [List.length_append, entry, finish]
  omega

end Crypto.Secp256k1.PointMul.RISCV64
