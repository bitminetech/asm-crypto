import Proofs.BlsFp12MulLine.ARMDispatch
import Proofs.BlsFp12MulLine.Values
import Proofs.BlsFp12Mul.Values
import Proofs.BlsFp6Mul.ARMAddSub

namespace Crypto.BlsFp12MulLine.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads Writes)
open Crypto.BlsFp6Mul.ARM64 (packed_words words_injective)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

structure ChildResult (initial curr out : Arm64.State) (site : Site) : Prop where
  value : Step (layout initial) site curr.mem out.mem
  returns : out.pc = curr.readReg64 .lr
  stack : out.sp = curr.sp
  live : out.status = .Running
  accumulator : out.readReg64 .x19 = curr.readReg64 .x19
  line : out.readReg64 .x20 = curr.readReg64 .x20
  reserved : out.readReg64 .x21 = curr.readReg64 .x21
  x18 : out.readReg64 .x18 = curr.readReg64 .x18
  vectors : out.vregs = curr.vregs
  fpsr : out.fpsr = curr.fpsr
  threadPointer : out.tpidrEl0 = curr.tpidrEl0

def lane (p : Word) (i : Fin 6) : Word := p + BitVec.ofNat 64 (48*i.val)

theorem lane_read {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Fp6Slot) (i : Fin 6) : Reads s.mem (lane (a.address (layout c.cpu)) i) := by
  intro j
  unfold lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_read _ _ (a.valid (layout_valid c)) (read_fp6 c ctx a) _ _
    (by change _ ≤ 288; have := i.isLt; have := j.isLt; omega)

theorem lane_write {base : Word} (c : Invocation base) {s : Arm64.State} (ctx : Context base c.cpu s)
    (a : Fp6Slot) (i : Fin 6) : Writes s.mem (lane (a.address (layout c.cpu)) i) := by
  intro j
  unfold lane
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_write _ _ (a.valid (layout_valid c)) (operation_write c ctx (.fp6 a (.rotate a))) _ _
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

theorem pool_separate {base : Word} (c : Invocation base) (dst : Fp6Slot) :
    (fullRegion (dst.address (layout c.cpu))).Disjoint (slice (constants base) 0 48) :=
  fun p h => output_constants c (.fp6 dst (.rotate dst)) p ⟨h.1,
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

end Crypto.BlsFp12MulLine.ARM64

namespace Crypto.BlsFp12MulLine.ARM64.Add6

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp6Add.ARM64 (Boundary table resultAddr leftAddr rightAddr laneAnswer program)
open Crypto.BlsFp6Add (laneRegion prefix_frame read_written)

set_option maxRecDepth 40000 in
theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Fp6Slot) (a b : Fp6Slot)
    (here : Located base c.cpu s (.fp6 dst (.add a b))) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
 :
    Boundary s := by
  have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
  have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
  have rightAt : rightAddr s = b.address (layout c.cpu) := here.second (b.operand 0) rfl
  have tableAt : table s = slice (constants base) 0 48 := by
    unfold table
    rw [here.pc]
    simp only [Site.callee, Callee.armDelta, constants, BlsFp2Mul.ARM64.constants, BlsFp2Mul.ARM64.wordRegion, slice, BitVec.add_zero, BitVec.add_assoc]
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
  · rw [dstAt]; exact dst.valid (layout_valid c)
  · rw [leftAt]; exact a.valid (layout_valid c)
  · rw [rightAt]; exact b.valid (layout_valid c)
  · rw [dstAt, leftAt]; exact dst.alias (layout_valid c) a
  · rw [dstAt, rightAt]; exact dst.alias (layout_valid c) b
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
theorem execute {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Fp6Slot) (a b : Fp6Slot)
    (here : Located base c.cpu s (.fp6 dst (.add a b))) (loaded : Loaded base s) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
 :
    let out := runDecoded BlsFp6Add.ARM64.code s
    ∃ events, LinkedExecution base s events out ∧ ChildResult c.cpu s out (.fp6 dst (.add a b)) ∧
      Crypto.Poly1305.ARM64.Replay (Image.add6.program base) s BlsFp6Add.ARM64.code events out := by
  let entry := base + BitVec.ofInt 64 arm64Add6Delta
  let bnd := boundary c dst a b here ctx ca cb
  obtain ⟨memory, ret, sp, status⟩ := BlsFp6Add.ARM64.native s bnd
  have code : checkStraightLine BlsFp6Add.ARM64.program 0 BlsFp6Add.ARM64.code = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay code
    (show s.pc = entry + BitVec.ofNat 64 0 by simpa only [BitVec.add_zero] using here.pc)
    (loaded.images .add6) (status.trans here.live)
  have regs := decoded_register_frame nativeSaved BlsFp6Add.ARM64.code s (by decide +kernel)
  have observed : Crypto.Poly1305.ARM64.Replay (Image.add6.program base) s BlsFp6Add.ARM64.code events
      (runDecoded BlsFp6Add.ARM64.code s) := path
  refine ⟨events, replay_linked (routine := .add6) path (checkStraightLine_permitted code),
    ⟨⟨?_, ?_⟩, ret, sp, status.trans here.live, regs.regs _ (by decide), regs.regs _ (by decide),
      regs.regs _ (by decide), regs.regs _ (by decide), regs.vectors, regs.fpsr, regs.threadPointer⟩, observed⟩
  · refine ⟨read6 (layout c.cpu) s.mem a + read6 (layout c.cpu) s.mem b, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
      have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
      have rightAt : rightAddr s = b.address (layout c.cpu) := here.second (b.operand 0) rfl
      change (readFp6 (BlsFp6Add.ARM64.execute s).mem (dst.address (layout c.cpu))).values =
        fromFp6 (read6 (layout c.cpu) s.mem a + read6 (layout c.cpu) s.mem b)
      rw [← dstAt, memory, read_collect]
      have laneValue (i : Fin 6) :
          readWords (BlsFp6Add.ARM64.prefixMemory s 6) (lane (resultAddr s) i) = laneAnswer s i :=
        read_written _ _ _ bnd.destination i 6 i.isLt
      simp only [laneValue, read6]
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

end Crypto.BlsFp12MulLine.ARM64.Add6

namespace Crypto.BlsFp12MulLine.ARM64.Sub6

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Mul (fromFp6 toFp6)
open Crypto.BlsFp12Mul (value_add value_sub)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp6Sub.ARM64 (Boundary table resultAddr leftAddr rightAddr laneAnswer program)
open Crypto.BlsFp6Sub (laneRegion prefix_frame read_written)

set_option maxRecDepth 40000 in
theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Fp6Slot) (a b : Fp6Slot)
    (here : Located base c.cpu s (.fp6 dst (.subtract a b))) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
 :
    Boundary s := by
  have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
  have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
  have rightAt : rightAddr s = b.address (layout c.cpu) := here.second (b.operand 0) rfl
  have tableAt : table s = slice (constants base) 0 48 := by
    unfold table
    rw [here.pc]
    simp only [Site.callee, Callee.armDelta, constants, BlsFp2Mul.ARM64.constants, BlsFp2Mul.ARM64.wordRegion, slice, BitVec.add_zero, BitVec.add_assoc]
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
  · rw [dstAt]; exact dst.valid (layout_valid c)
  · rw [leftAt]; exact a.valid (layout_valid c)
  · rw [rightAt]; exact b.valid (layout_valid c)
  · rw [dstAt, leftAt]; exact dst.alias (layout_valid c) a
  · rw [dstAt, rightAt]; exact dst.alias (layout_valid c) b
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
theorem execute {base : Word} (c : Invocation base) {s : Arm64.State} (dst : Fp6Slot) (a b : Fp6Slot)
    (here : Located base c.cpu s (.fp6 dst (.subtract a b))) (loaded : Loaded base s) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem (a.address (layout c.cpu))).canonical)
    (cb : (readFp6 s.mem (b.address (layout c.cpu))).canonical)
 :
    let out := runDecoded BlsFp6Sub.ARM64.code s
    ∃ events, LinkedExecution base s events out ∧ ChildResult c.cpu s out (.fp6 dst (.subtract a b)) ∧
      Crypto.Poly1305.ARM64.Replay (Image.subtract6.program base) s BlsFp6Sub.ARM64.code events out := by
  let entry := base + BitVec.ofInt 64 arm64Sub6Delta
  let bnd := boundary c dst a b here ctx ca cb
  obtain ⟨memory, ret, sp, status⟩ := BlsFp6Sub.ARM64.native s bnd
  have code : checkStraightLine BlsFp6Sub.ARM64.program 0 BlsFp6Sub.ARM64.code = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay code
    (show s.pc = entry + BitVec.ofNat 64 0 by simpa only [BitVec.add_zero] using here.pc)
    (loaded.images .subtract6) (status.trans here.live)
  have regs := decoded_register_frame nativeSaved BlsFp6Sub.ARM64.code s (by decide +kernel)
  have observed : Crypto.Poly1305.ARM64.Replay (Image.subtract6.program base) s BlsFp6Sub.ARM64.code events
      (runDecoded BlsFp6Sub.ARM64.code s) := path
  refine ⟨events, replay_linked (routine := .subtract6) path (checkStraightLine_permitted code),
    ⟨⟨?_, ?_⟩, ret, sp, status.trans here.live, regs.regs _ (by decide), regs.regs _ (by decide),
      regs.regs _ (by decide), regs.regs _ (by decide), regs.vectors, regs.fpsr, regs.threadPointer⟩, observed⟩
  · refine ⟨read6 (layout c.cpu) s.mem a - read6 (layout c.cpu) s.mem b, ?_, ?_⟩
    · simp only [Op6.eval, slots_read6]
      rfl
    · have dstAt : resultAddr s = dst.address (layout c.cpu) := here.output
      have leftAt : leftAddr s = a.address (layout c.cpu) := here.first
      have rightAt : rightAddr s = b.address (layout c.cpu) := here.second (b.operand 0) rfl
      change (readFp6 (BlsFp6Sub.ARM64.execute s).mem (dst.address (layout c.cpu))).values =
        fromFp6 (read6 (layout c.cpu) s.mem a - read6 (layout c.cpu) s.mem b)
      rw [← dstAt, memory, read_collect]
      have laneValue (i : Fin 6) :
          readWords (BlsFp6Sub.ARM64.prefixMemory s 6) (lane (resultAddr s) i) = laneAnswer s i :=
        read_written _ _ _ bnd.destination i 6 i.isLt
      simp only [laneValue, read6]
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

end Crypto.BlsFp12MulLine.ARM64.Sub6
