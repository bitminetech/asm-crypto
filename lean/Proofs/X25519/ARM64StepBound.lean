import Proofs.X25519.ARM64LinkedBoundary
import Proofs.X25519Invert.ARM64Equal

namespace Crypto.X25519.Ladder.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (Replay checkStraightLine_permitted localInstruction)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)

structure BoundedReplay (base : BitVec 64) (s out : Arm64.State) (bound : Nat) : Prop where
  ran : ∃ events : List InstructionObservation, LinkedReplay base s events out ∧ events.length ≤ bound

theorem BoundedReplay.append {base : BitVec 64} {s m out : Arm64.State} {first last : Nat}
    (a : BoundedReplay base s m first) (b : BoundedReplay base m out last) :
    BoundedReplay base s out (first + last) := by
  obtain ⟨left, front, leftSize⟩ := a.ran
  obtain ⟨right, back, rightSize⟩ := b.ran
  exact ⟨⟨left ++ right, front.append back, by rw [List.length_append]; omega⟩⟩

theorem BoundedReplay.weaken {base : BitVec 64} {s out : Arm64.State} {bound more : Nat}
    (run : BoundedReplay base s out bound) (fits : bound ≤ more) :
    BoundedReplay base s out more := by
  obtain ⟨e, path, length⟩ := run.ran
  exact ⟨⟨e, path, length.trans fits⟩⟩

theorem BoundedReplay.localPath {base : BitVec 64} {program : Arm64.Program} {s out : Arm64.State}
    {ops : List Arm64.Instr} {events : List InstructionObservation}
    (path : Replay program s ops events out) (linked : ImageAt base program) (forms : ops.all localInstruction = true) :
    BoundedReplay base s out ops.length := by
  refine ⟨⟨events, LinkedReplay.ofLocal path linked forms, ?_⟩⟩
  rw [path.decoded_events, decodedEvents_length]

private theorem call_bound {base : BitVec 64} {s out : Arm64.State} {i : Fin 24}
    (path : Replay (image base) s [callInstr i] [instructionObservation (callInstr i) s] out) :
    BoundedReplay base s out 1 := ⟨⟨_, LinkedReplay.ofCall path, by simp⟩⟩

private theorem work_bound {base : BitVec 64} {s out : Arm64.State} {i : Fin 24} {job : Work}
    (run : InvokedWork base i job s out) : BoundedReplay base s out 200 := by
  obtain ⟨_, _, prep, call, ⟨_, work⟩, _, _⟩ := run.lowered
  have front := BoundedReplay.localPath prep .ladder (checkStraightLine_permitted (prepare_checked i))
  have body := BoundedReplay.localPath work (.field job) (allWorkLocal job)
  have prefixSize : ∀ i : Fin 24, (planAt i).prepare.length ≤ 3 := by decide +kernel
  have bodySize : (WorkCode job).length ≤ 196 := by
    cases job
    · change Crypto.Ed25519.Add.ARM64.program.length ≤ 196; decide +kernel
    · change Crypto.Ed25519.Sub.ARM64.program.length ≤ 196; decide +kernel
    · change Crypto.X25519.Mul.Standard.ARM64.program.length ≤ 196; decide +kernel
    · change Crypto.X25519.MulA24.ARM64.program.length ≤ 196; decide +kernel
  have fit := prefixSize i
  exact (front.append ((call_bound call).append body)).weaken (by omega)

private theorem swap_bound {base : BitVec 64} {s out : Arm64.State} {i : Fin 24}
    {left right : Slot} {swap : Bool} (run : InvokedSwap base i left right swap s out) :
    BoundedReplay base s out 40 := by
  obtain ⟨_, _, _, prep, call, body⟩ := run.trace
  have front := BoundedReplay.localPath prep .ladder (checkStraightLine_permitted (prepare_checked i))
  have operation := BoundedReplay.localPath body .swap
    (checkStraightLine_permitted Crypto.X25519Cswap.ARM64.image_checked)
  have prefixSize : ∀ i : Fin 24, (planAt i).prepare.length ≤ 3 := by decide +kernel
  have fit := prefixSize i
  have size : Crypto.X25519Cswap.ARM64.code.length = 26 := by decide +kernel
  exact (front.append ((call_bound call).append operation)).weaken (by omega)

private theorem swap_pair_bound {base : BitVec 64} {s out : Arm64.State} {i j : Fin 24} {swap : Bool}
    (run : SwapPairAt base i j swap s out) : BoundedReplay base s out 80 := by
  obtain ⟨_, x, z⟩ := run.swaps
  exact (swap_bound x).append (swap_bound z)

private theorem work_chain_bound {base : BitVec 64} {s out : Arm64.State} {i length : Nat}
    (run : WorkCalls base i length s out) (live : out.status = .Running) :
    BoundedReplay base s out (200 * length) := by
  induction run with
  | nil => exact ⟨⟨[], .nil _ live, by simp⟩⟩
  | cons _ head _ ih =>
    exact ((work_bound head).append (ih live)).weaken (by omega)

private theorem round_bound {base : BitVec 64} {s out : Arm64.State} {scalar : Nat} {i : Fin 255}
    {previous : Bool} (run : RoundRun base s out scalar i previous) : BoundedReplay base s out 4000 := by
  obtain ⟨_, _, prep, mask⟩ := run.maskPath
  obtain ⟨_, _, swaps, ⟨_, remembered⟩, work, ⟨_, latch⟩⟩ := run.calls
  have front := BoundedReplay.localPath prep .ladder (checkStraightLine_permitted mask_replay_bytes.1)
  have shifted := LinkedReplay.ofReplay mask .ladder (by
    intro op hit
    rcases List.mem_cons.mp hit with rfl | tail
    · exact .indexed
    · exact .ordinary (.localStep (List.all_eq_true.mp
        (checkStraightLine_permitted mask_replay_bytes.2.2) op tail)))
  have choice : BoundedReplay base _ _ 4 := ⟨⟨_, shifted, by rw [mask.decoded_events, decodedEvents_length]; decide⟩⟩
  have remember := BoundedReplay.localPath remembered .ladder (by decide +kernel)
  have count := BoundedReplay.localPath latch .ladder (checkStraightLine_permitted loop_control_bytes.2.1)
  exact (front.append (choice.append ((swap_pair_bound swaps).append
    (remember.append ((work_chain_bound work latch.running).append count))))).weaken (by decide)

private theorem loop_bound {base : BitVec 64} {s out : Arm64.State} {scalar n : Nat}
    {previous last : Bool} (run : LoopRun base scalar n previous s last out) :
    BoundedReplay base s out (4000 * (n + 1)) := by
  induction run with
  | last round => exact round_bound round
  | more _ round _ ih => exact ((round_bound round).append ih).weaken (by omega)

namespace InverseBound

open Crypto.X25519.Invert.ARM64
open Crypto.X25519.Invert (exponent)
open Crypto.AES128CTR.ARM64 (preparedCallEvents)

private theorem product_length (site : CallSite) (s : Arm64.State) : (site.events s).length = 152 := by
  simp only [CallSite.events, preparedCallEvents, List.length_append, decodedEvents_length, List.length_singleton]
  cases site <;> decide +kernel

private theorem round_length (s : Arm64.State) (i : Fin 255) : (roundEvents s i).length ≤ 312 := by
  unfold roundEvents productEvents
  cases bit : exponent.testBit i.val <;>
    simp only [bit, Bool.false_eq_true, if_false, if_true, List.length_append, List.length_singleton, decodedEvents_length, product_length] <;>
    decide +kernel

private theorem loop_length (s : Arm64.State) (n : Nat) (fits : n < 255) : (loopEvents n fits s).length ≤ 312 * (n + 1) := by
  induction n generalizing s with
  | zero => exact round_length s ⟨0, fits⟩
  | succ n ih =>
    simp only [loopEvents, List.length_append]
    have first := round_length s ⟨n + 1, fits⟩
    have rest := ih (runRound s ⟨n + 1, fits⟩) (by omega)
    omega

theorem boundary_bound (s : Arm64.State) : (boundaryEvents s).length ≤ 80000 := by
  simp only [boundaryEvents, List.length_append, decodedEvents_length]
  have rounds := loop_length (runDecoded entry s) 254 (by decide)
  have first : entry.length = 14 := by decide +kernel
  have last : finish.length = 12 := by decide +kernel
  omega

end InverseBound

private theorem inverse_bound {base : BitVec 64} {s out : Arm64.State}
    (run : InvokedInverse base s out) : BoundedReplay base s out 80004 := by
  obtain ⟨_, _, prep, call, body⟩ := run.path
  have front := BoundedReplay.localPath prep .ladder (checkStraightLine_permitted (prepare_checked invertSite))
  have inverse : BoundedReplay base _ _ 80000 := ⟨⟨_, LinkedReplay.ofInverse body, InverseBound.boundary_bound _⟩⟩
  exact (front.append ((call_bound call).append inverse)).weaken (by decide)

private theorem affine_bound {base : BitVec 64} {s out : Arm64.State}
    (run : AffineRun base s out) : BoundedReplay base s out 80300 := by
  obtain ⟨_, _, inverse, product, _, _, _, load, reduce⟩ := run.path
  have tailA := BoundedReplay.localPath load .ladder (checkStraightLine_permitted load_replay_bytes)
  have tailB := BoundedReplay.localPath reduce .ladder (checkStraightLine_permitted reduce_replay_bytes)
  exact ((inverse_bound inverse).append ((work_bound product).append (tailA.append tailB))).weaken (by decide)

private theorem finish_bound {base : BitVec 64} {s out : Arm64.State} {last : Bool}
    (run : FinishRun base s out last) : BoundedReplay base s out 80400 := by
  obtain ⟨_, mask⟩ := run.maskPath
  obtain ⟨_, swaps, tail⟩ := run.path
  have front := BoundedReplay.localPath mask .ladder (checkStraightLine_permitted final_mask_replay_bytes)
  exact (front.append ((swap_pair_bound swaps).append (affine_bound tail))).weaken (by decide)

private theorem body_bound {base : BitVec 64} {s out : Arm64.State} {scalar u : Crypto.X25519.Add.FieldElement}
    (run : BodyRun base s out scalar u) : BoundedReplay base s out 1101000 := by
  obtain ⟨_, reduced, _, loop, tail, output⟩ := run.path
  have result := BoundedReplay.localPath output .ladder (output_forms _)
  have size : ∀ z : Bool, (outputCode z).length ≤ 8 := by decide +kernel
  have fit := size (decide (zeroProbe (Crypto.Ed25519.Freeze.ARM64.outputWords reduced) = 0#64))
  exact ((loop_bound loop).append ((finish_bound tail).append result)).weaken (by omega)

private theorem entry_bound {base : BitVec 64} {s : Arm64.State} (run : EntryReplay base s) :
    BoundedReplay base s (pointEntry (prologue s)) 32 := by
  obtain ⟨_, save⟩ := run.before
  obtain ⟨_, scalar⟩ := run.scalar
  obtain ⟨_, coord⟩ := run.coordinate
  obtain ⟨_, points⟩ := run.points
  have a := BoundedReplay.localPath save .ladder (checkStraightLine_permitted entry_bytes.1)
  have b := BoundedReplay.localPath scalar .ladder (checkStraightLine_permitted entry_bytes.2.1)
  have c := BoundedReplay.localPath coord .ladder (checkStraightLine_permitted entry_bytes.2.2.1)
  have d := BoundedReplay.localPath points .ladder (checkStraightLine_permitted entry_bytes.2.2.2)
  exact (a.append (b.append (c.append d))).weaken (by decide)

def instructionBound : Nat := 1101100

theorem NativeResult.bounded {base : BitVec 64} {c : Caller base} {out : Arm64.State}
    (run : NativeResult c out) : BoundedReplay base c.cpu out instructionBound := by
  obtain ⟨_, entry, body, _, _, tail⟩ := run.path
  have leave := BoundedReplay.localPath tail .ladder (checkStraightLine_permitted epilogue_replay_bytes)
  exact ((entry_bound entry).append ((body_bound body).append leave)).weaken (by decide)

end Crypto.X25519.Ladder.ARM64
