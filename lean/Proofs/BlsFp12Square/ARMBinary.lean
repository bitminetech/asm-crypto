import Proofs.BlsFp12Square.ARMChildResult
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp6Mul.ARMAddSub

namespace Crypto.BlsFp12Square.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp6Mul.ARM64 (packed_words words_injective)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

theorem output_alias {base : Word} (c : Invocation base) (out : Destination) (a : Operand)
    (forResult : ∀ j, out = .result j → ∃ i, a = .scratch i) :
    out.address (layout c.cpu) = a.address (layout c.cpu) ∨
      (fullRegion (out.address (layout c.cpu))).Disjoint (fullRegion (a.address (layout c.cpu))) := by
  cases out with
  | scratch i => exact scratch_alias c i a
  | result j =>
    obtain ⟨i, rfl⟩ := forResult j rfl
    exact .inr (result_scratch_apart c j i)

def lane (p : Word) (i : Fin 6) : Word := p + BitVec.ofNat 64 (48*i.val)

theorem lane_read {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Operand) (i : Fin 6) : Reads s.mem (lane (a.address (layout c.cpu)) i) := by
  intro j
  unfold lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ (operand_valid (layout_valid c) a) (area_read c ctx a) _ _
    (by change _ ≤ 288; have := i.isLt; have := j.isLt; omega)

theorem lane_write {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Destination) (i : Fin 6) : Writes s.mem (lane (a.address (layout c.cpu)) i) := by
  intro j
  unfold lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_write _ _ (output_valid c a) (area_write c ctx a) _ _
    (by change _ ≤ 288; have := i.isLt; have := j.isLt; omega)

set_option maxHeartbeats 3000000 in
theorem lane_canonical {m : Arm64.Memory} {p : Word} (bound : (readFp6 m p).canonical) (i : Fin 6) :
    (readWords m (lane p i)).value < modulus := by
  rcases bound with ⟨⟨lo0, hi0⟩, ⟨lo1, hi1⟩, ⟨lo2, hi2⟩⟩
  fin_cases i <;>
    simp only [lane, readFp6, BlsFp6Neg.readFp2, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
      BlsFp6Neg.coefficientOffset, BitVec.add_zero, BitVec.add_assoc] at *
  all_goals first | exact lo0 | exact hi0 | exact lo1 | exact hi1 | exact lo2 | exact hi2

theorem pool_valid {base : Word} (c : Invocation base) : (slice (constants base) 0 48).Valid :=
  slice_valid _ 0 48 c.constantsValid (by change 48 ≤ 56; decide) (by decide)

theorem pool_separate {base : Word} (c : Invocation base) (dst : Destination) :
    (fullRegion (dst.address (layout c.cpu))).Disjoint (slice (constants base) 0 48) :=
  fun p h => result_constants c dst p ⟨h.1,
    slice_inside _ 0 48 c.constantsValid (by change 48 ≤ 56; decide) (by decide) p h.2⟩

theorem pool_value {base : Word} {start s : Arm64.State} (ctx : Context base start s) :
    readWords s.mem (slice (constants base) 0 48).base = modulusWords := by
  change readWords s.mem ((constants base).base + 0#64) = _
  rw [BitVec.add_zero]
  apply words_injective
  rw [← packed_words, ctx.modulus, BlsFpNeg.modulusWords_value]

theorem pool_read {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s) :
    Reads s.mem (slice (constants base) 0 48).base := by
  intro j
  exact caller_region_read _ _ (pool_valid c)
    (fun p h => ctx.readable _ _ (c.readConstants p (slice_inside _ 0 48 c.constantsValid
      (by change 48 ≤ 56; decide) (by decide) p h))) _ _ (by change _ ≤ 48; have := j.isLt; omega)

def collect (x : Fin 6 → Words) : Coefficients :=
  ⟨⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩⟩

theorem read_collect (m : Arm64.Memory) (p : Word) :
    readFp6 m p = collect (fun i => readWords m (lane p i)) := by
  simp [readFp6, collect, lane, BlsFp6Neg.readFp2, BlsFp6Neg.gatherFp6, BlsFp6Neg.coefficientRegion,
    BlsFp6Neg.coefficientOffset, BitVec.add_assoc]

end Crypto.BlsFp12Square.ARM64

namespace Crypto.BlsFp12Square.ARM64.Add

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp6Add.ARM64 (Boundary table resultAddr leftAddr rightAddr laneAnswer program)
open Crypto.BlsFp6Add (laneRegion prefix_frame read_written)

set_option maxRecDepth 40000 in
theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Destination) (a b : Operand)
    (here : Located base c.cpu s ⟨dst, .add a b⟩) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    (aliasA : ∀ j, dst = .result j → ∃ i, a = .scratch i) (aliasB : ∀ j, dst = .result j → ∃ i, b = .scratch i) :
    Boundary s := by
  have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
  have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
  have rightAt : rightAddr s = b.address (layout c.cpu) := here.second b rfl
  have tableAt : table s = slice (constants base) 0 48 := by
    unfold table
    rw [here.pc]
    simp only [Operation.callee, armDelta, constants, BlsFp6Mul.ARM64.constants,
      BlsFp2Mul.ARM64.constants, BlsFp2Mul.ARM64.wordRegion, slice, BitVec.add_zero, BitVec.add_assoc]
    rfl
  refine {
    live := here.live
    destination := ?_
    left := ?_
    right := ?_
    aliasLeft := ?_,aliasRight := ?_
    tableValid := ?_
    tableSeparate := ?_
    tableBytes := ?_
    tableRead := ?_,leftRead := ?_
    rightRead := ?_
    resultWrite := ?_
    leftCanonical := ?_
    rightCanonical := ?_
  }
  · rw [dstAt]; exact output_valid c dst
  · rw [leftAt]; exact operand_valid (layout_valid c) a
  · rw [rightAt]; exact operand_valid (layout_valid c) b
  · rw [dstAt, leftAt]; exact output_alias c dst a aliasA
  · rw [dstAt, rightAt]; exact output_alias c dst b aliasB
  · rw [tableAt]; exact pool_valid c
  · rw [dstAt, tableAt]; exact pool_separate c dst
  · rw [tableAt]; exact pool_value ctx
  · rw [tableAt]; exact pool_read c ctx
  · intro i; rw [leftAt]; exact lane_read c ctx a i
  · intro i; rw [rightAt]; exact lane_read c ctx b i
  · intro i; rw [dstAt]; exact lane_write c ctx dst i
  · intro i; rw [leftAt]; exact lane_canonical ca i
  · intro i; rw [rightAt]; exact lane_canonical cb i

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4500000 in
theorem execute {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Destination) (a b : Operand)
    (here : Located base c.cpu s ⟨dst, .add a b⟩) (loaded : Loaded base s) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    (aliasA : ∀ j, dst = .result j → ∃ i, a = .scratch i) (aliasB : ∀ j, dst = .result j → ∃ i, b = .scratch i) :
    let out := runDecoded BlsFp6Add.ARM64.code s
    ∃ events, LinkedExecution base s events out ∧ ChildResult c.cpu s out ⟨dst, .add a b⟩ ∧
      Crypto.Poly1305.ARM64.Replay (Image.addition.program base) s BlsFp6Add.ARM64.code events out := by
  let entry := base + BitVec.ofInt 64 arm64AddDelta
  let bnd := boundary c dst a b here ctx ca cb aliasA aliasB
  obtain ⟨memory, ret, sp, status⟩ := BlsFp6Add.ARM64.native s bnd
  have code : checkStraightLine BlsFp6Add.ARM64.program 0 BlsFp6Add.ARM64.code = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay code
    (show s.pc = entry + BitVec.ofNat 64 0 by simpa only [BitVec.add_zero] using here.pc)
    (loaded.images .addition) (status.trans here.live)
  have regs := decoded_register_frame nativeSaved BlsFp6Add.ARM64.code s (by decide +kernel)
  have observed : Crypto.Poly1305.ARM64.Replay (Image.addition.program base) s BlsFp6Add.ARM64.code events
      (runDecoded BlsFp6Add.ARM64.code s) := path
  refine ⟨events, replay_linked (routine := .addition) path (checkStraightLine_permitted code),
    ⟨⟨?_, ?_⟩, ret, sp, status.trans here.live, regs.regs _ (by decide), regs.regs _ (by decide),
      regs.regs _ (by decide), regs.regs _ (by decide), regs.vectors, regs.fpsr, regs.threadPointer⟩, observed⟩
  · have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
    have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
    have rightAt : rightAddr s = b.address (layout c.cpu) := here.second b rfl
    change (readFp6 (BlsFp6Add.ARM64.execute s).mem (dst.address (layout c.cpu))).values =
      fromFp6 (Operation.evaluate (read (layout c.cpu) s.mem) (.add a b))
    rw [← dstAt, memory, read_collect]
    have laneValue (i : Fin 6) :
        readWords (BlsFp6Add.ARM64.prefixMemory s 6) (lane (resultAddr s) i) = laneAnswer s i :=
      read_written _ _ _ bnd.destination i 6 i.isLt
    simp only [laneValue, Operation.evaluate, read]
    rw [value_add _ _ ca cb, ← leftAt, ← rightAt]
    rw [read_collect s.mem (leftAddr s), read_collect s.mem (rightAddr s)]
    have each (i : Fin 6) :
        (laneAnswer s i).value =
          BlsFpAdd.reference (readWords s.mem (lane (leftAddr s) i)).bytes
            (readWords s.mem (lane (rightAddr s) i)).bytes :=
      BlsFpAdd.residues_reference _ _ (bnd.leftCanonical i) (bnd.rightCanonical i)
    exact Prod.ext (Prod.ext (each 0) (each 1))
      (Prod.ext (Prod.ext (each 2) (each 3)) (Prod.ext (each 4) (each 5)))
  · intro p _ noWrite
    change (BlsFp6Add.ARM64.execute s).mem.cells p = _
    rw [memory]
    have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
    exact prefix_frame _ _ _ bnd.destination 6 p (dstAt.symm ▸ noWrite)

end Crypto.BlsFp12Square.ARM64.Add

namespace Crypto.BlsFp12Square.ARM64.Sub

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp6Sub.ARM64 (Boundary table resultAddr leftAddr rightAddr laneAnswer program)
open Crypto.BlsFp6Sub (laneRegion prefix_frame read_written)

set_option maxRecDepth 40000 in
theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Destination) (a b : Operand)
    (here : Located base c.cpu s ⟨dst, .subtract a b⟩) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    (aliasA : ∀ j, dst = .result j → ∃ i, a = .scratch i) (aliasB : ∀ j, dst = .result j → ∃ i, b = .scratch i) :
    Boundary s := by
  have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
  have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
  have rightAt : rightAddr s = b.address (layout c.cpu) := here.second b rfl
  have tableAt : table s = slice (constants base) 0 48 := by
    unfold table
    rw [here.pc]
    simp only [Operation.callee, armDelta, constants, BlsFp6Mul.ARM64.constants,
      BlsFp2Mul.ARM64.constants, BlsFp2Mul.ARM64.wordRegion, slice, BitVec.add_zero, BitVec.add_assoc]
    rfl
  refine {
    live := here.live
    destination := ?_
    left := ?_
    right := ?_
    aliasLeft := ?_,aliasRight := ?_
    tableValid := ?_
    tableSeparate := ?_
    tableBytes := ?_
    tableRead := ?_,leftRead := ?_
    rightRead := ?_
    resultWrite := ?_
    leftCanonical := ?_
    rightCanonical := ?_
  }
  · rw [dstAt]; exact output_valid c dst
  · rw [leftAt]; exact operand_valid (layout_valid c) a
  · rw [rightAt]; exact operand_valid (layout_valid c) b
  · rw [dstAt, leftAt]; exact output_alias c dst a aliasA
  · rw [dstAt, rightAt]; exact output_alias c dst b aliasB
  · rw [tableAt]; exact pool_valid c
  · rw [dstAt, tableAt]; exact pool_separate c dst
  · rw [tableAt]; exact pool_value ctx
  · rw [tableAt]; exact pool_read c ctx
  · intro i; rw [leftAt]; exact lane_read c ctx a i
  · intro i; rw [rightAt]; exact lane_read c ctx b i
  · intro i; rw [dstAt]; exact lane_write c ctx dst i
  · intro i; rw [leftAt]; exact lane_canonical ca i
  · intro i; rw [rightAt]; exact lane_canonical cb i

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4500000 in
theorem execute {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Destination) (a b : Operand)
    (here : Located base c.cpu s ⟨dst, .subtract a b⟩) (loaded : Loaded base s) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
    (aliasA : ∀ j, dst = .result j → ∃ i, a = .scratch i) (aliasB : ∀ j, dst = .result j → ∃ i, b = .scratch i) :
    let out := runDecoded BlsFp6Sub.ARM64.code s
    ∃ events, LinkedExecution base s events out ∧ ChildResult c.cpu s out ⟨dst, .subtract a b⟩ ∧
      Crypto.Poly1305.ARM64.Replay (Image.subtract.program base) s BlsFp6Sub.ARM64.code events out := by
  let entry := base + BitVec.ofInt 64 arm64SubDelta
  let bnd := boundary c dst a b here ctx ca cb aliasA aliasB
  obtain ⟨memory, ret, sp, status⟩ := BlsFp6Sub.ARM64.native s bnd
  have code : checkStraightLine BlsFp6Sub.ARM64.program 0 BlsFp6Sub.ARM64.code = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay code
    (show s.pc = entry + BitVec.ofNat 64 0 by simpa only [BitVec.add_zero] using here.pc)
    (loaded.images .subtract) (status.trans here.live)
  have regs := decoded_register_frame nativeSaved BlsFp6Sub.ARM64.code s (by decide +kernel)
  have observed : Crypto.Poly1305.ARM64.Replay (Image.subtract.program base) s BlsFp6Sub.ARM64.code events
      (runDecoded BlsFp6Sub.ARM64.code s) := path
  refine ⟨events, replay_linked (routine := .subtract) path (checkStraightLine_permitted code),
    ⟨⟨?_, ?_⟩, ret, sp, status.trans here.live, regs.regs _ (by decide), regs.regs _ (by decide),
      regs.regs _ (by decide), regs.regs _ (by decide), regs.vectors, regs.fpsr, regs.threadPointer⟩, observed⟩
  · have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
    have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
    have rightAt : rightAddr s = b.address (layout c.cpu) := here.second b rfl
    change (readFp6 (BlsFp6Sub.ARM64.execute s).mem (dst.address (layout c.cpu))).values =
      fromFp6 (Operation.evaluate (read (layout c.cpu) s.mem) (.subtract a b))
    rw [← dstAt, memory, read_collect]
    have laneValue (i : Fin 6) :
        readWords (BlsFp6Sub.ARM64.prefixMemory s 6) (lane (resultAddr s) i) = laneAnswer s i :=
      read_written _ _ _ bnd.destination i 6 i.isLt
    simp only [laneValue, Operation.evaluate, read]
    rw [value_sub _ _ ca cb, ← leftAt, ← rightAt]
    rw [read_collect s.mem (leftAddr s), read_collect s.mem (rightAddr s)]
    have each (i : Fin 6) :
        (laneAnswer s i).value =
          BlsFpSub.reference (readWords s.mem (lane (leftAddr s) i)).bytes
            (readWords s.mem (lane (rightAddr s) i)).bytes :=
      BlsFpSub.residues_reference _ _ (bnd.leftCanonical i) (bnd.rightCanonical i)
    exact Prod.ext (Prod.ext (each 0) (each 1))
      (Prod.ext (Prod.ext (each 2) (each 3)) (Prod.ext (each 4) (each 5)))
  · intro p _ noWrite
    change (BlsFp6Sub.ARM64.execute s).mem.cells p = _
    rw [memory]
    have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
    exact prefix_frame _ _ _ bnd.destination 6 p (dstAt.symm ▸ noWrite)

end Crypto.BlsFp12Square.ARM64.Sub
