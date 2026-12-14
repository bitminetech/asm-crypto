import Proofs.BlsFp12Inverse.ARMBinary

namespace Crypto.BlsFp12Inverse.ARM64.Neg

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Inverse (value_neg)
open Crypto.BlsFp12Mul.ARM64 (lane lane_canonical read_collect)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg (negateWords_reference)
open Crypto.BlsFp6Inverse.ARM64 (childBase)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp6NegStandard.ARM64 (Boundary table resultAddr leftAddr laneAnswer program)
open Crypto.BlsFp6Neg (laneRegion prefix_frame read_written)

set_option maxRecDepth 40000 in
theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (dst : Destination) (a : Operand)
    (here : Entered base c.cpu s ⟨dst, .negate a⟩ offset) (ctx : Context base c.cpu s)
    (apart : a.apart dst = true)
    (ca : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical)
     :
    Boundary s := by
  have dstAt : resultAddr s = (layout c.cpu).address dst.group dst.index := here.argument1 (.target dst) rfl
  have leftAt : leftAddr s = (layout c.cpu).address a.group a.index := here.argument0 (.source a) rfl
  have tableAt : table s = pool base .negate := by
    unfold table
    rw [here.pc]
    rfl
  refine {
    live := here.live
    destination := ?_
    left := ?_
    aliasLeft := ?_
    tableValid := ?_
    tableSeparate := ?_
    tableBytes := ?_
    tableRead := ?_,leftRead := ?_
    resultWrite := ?_
    leftCanonical := ?_
  }
  · rw [dstAt]; exact field_valid (valid_layout c) dst.group dst.index
  · rw [leftAt]; exact field_valid (valid_layout c) a.group a.index
  · rw [dstAt, leftAt]; exact .inr (fun p h => apart_fields (valid_layout c) apart p ⟨h.2,h.1⟩)
  · rw [tableAt]; exact c.validPool .negate
  · rw [dstAt, tableAt]; exact pool_separate c dst .negate
  · rw [tableAt]; exact ctx.modulus c .negate
  · rw [tableAt]; exact pool_read c ctx
  · intro i; rw [leftAt]; exact lane_read c ctx a i
  · intro i; rw [dstAt]; exact lane_write c ctx dst i
  · intro i; rw [leftAt]; exact lane_canonical ca i

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
private theorem prefix_value (s : Arm64.State) (bound : Boundary s) :
    (readFp6 (BlsFp6NegStandard.ARM64.prefixMemory s 6) (resultAddr s)).values =
      BlsFp6Neg.reference (readFp6 s.mem (leftAddr s)).bytes := by
  rw [read_collect, read_collect s.mem (leftAddr s)]
  have laneValue (i : Fin 6) :
      readWords (BlsFp6NegStandard.ARM64.prefixMemory s 6) (lane (resultAddr s) i) = laneAnswer s i :=
    read_written _ _ _ bound.destination i 6 i.isLt
  have each (i : Fin 6) :
      (laneAnswer s i).value = BlsFpNeg.reference (readWords s.mem (lane (leftAddr s) i)).bytes := by
    have eq := negateWords_reference (readWords s.mem (lane (leftAddr s) i)) (bound.leftCanonical i)
    unfold BlsFpNeg.Result at eq
    rw [BlsFpNeg.ofLE_words] at eq
    exact eq
  change (((readWords _ (lane (resultAddr s) 0)).value, (readWords _ (lane (resultAddr s) 1)).value),
    ((readWords _ (lane (resultAddr s) 2)).value, (readWords _ (lane (resultAddr s) 3)).value),
    ((readWords _ (lane (resultAddr s) 4)).value, (readWords _ (lane (resultAddr s) 5)).value)) = _
  rw [laneValue 0, laneValue 1, laneValue 2, laneValue 3, laneValue 4, laneValue 5]
  exact Prod.ext (Prod.ext (each 0) (each 1))
    (Prod.ext (Prod.ext (each 2) (each 3)) (Prod.ext (each 4) (each 5)))

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4500000 in
theorem execute {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (dst : Destination) (a : Operand)
    (here : Entered base c.cpu s ⟨dst, .negate a⟩ offset) (ctx : Context base c.cpu s)
    (apart : a.apart dst = true)
    (ca : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical)
     :
    let out := runDecoded BlsFp6NegStandard.ARM64.code s
    ∃ events, ChildResult base c.cpu s out ⟨dst, .negate a⟩ events ∧
      Crypto.Poly1305.ARM64.Replay (imageAt base .negate) s BlsFp6NegStandard.ARM64.code events out := by
  let entry := childBase base arm64NegDelta
  let bnd := boundary c dst a here ctx apart ca
  obtain ⟨memory, ret, sp, status, _⟩ := BlsFp6NegStandard.ARM64.native s bnd
  have code : checkStraightLine BlsFp6NegStandard.ARM64.program 0 BlsFp6NegStandard.ARM64.code = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay code
    (show s.pc = entry + BitVec.ofNat 64 0 by simpa only [BitVec.add_zero] using here.pc)
    (ctx.loaded .negate) (status.trans here.live)
  have regs := decoded_register_frame nativeSaved BlsFp6NegStandard.ARM64.code s (by decide +kernel)
  have observed : Crypto.Poly1305.ARM64.Replay (imageAt base .negate) s BlsFp6NegStandard.ARM64.code events
      (runDecoded BlsFp6NegStandard.ARM64.code s) := path
  refine ⟨events, ⟨replay_linked (routine := Image.negate) path (checkStraightLine_permitted code),
    ⟨?_, ?_⟩, ret, status.trans here.live, sp, registers regs⟩, observed⟩
  · have dstAt : resultAddr s = (layout c.cpu).address dst.group dst.index := here.argument1 (.target dst) rfl
    have leftAt : leftAddr s = (layout c.cpu).address a.group a.index := here.argument0 (.source a) rfl
    change (readFp6 (BlsFp6NegStandard.ARM64.execute s).mem ((layout c.cpu).address dst.group dst.index)).values =
      fromFp6 (Operation.evaluate (read (layout c.cpu) s.mem) (.negate a))
    rw [← dstAt, memory]
    change (readFp6 (BlsFp6NegStandard.ARM64.prefixMemory s 6) (resultAddr s)).values =
      fromFp6 (-(Crypto.BlsFp6Mul.toFp6 (readFp6 s.mem ((layout c.cpu).address a.group a.index)).bytes))
    rw [value_neg _ ca, ← leftAt]
    exact prefix_value s bnd
  · intro p _ noWrite
    change (BlsFp6NegStandard.ARM64.execute s).mem.cells p = _
    rw [memory]
    have dstAt : resultAddr s = (layout c.cpu).address dst.group dst.index := here.argument1 (.target dst) rfl
    exact prefix_frame _ _ _ bnd.destination 6 p (dstAt.symm ▸ noWrite)

end Crypto.BlsFp12Inverse.ARM64.Neg
