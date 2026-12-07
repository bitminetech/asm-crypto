import Proofs.BlsFp12Inverse.ARMBinary

namespace Crypto.BlsFp12Inverse.ARM64.Sub

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (value_sub)
open Crypto.BlsFp12Mul.ARM64 (lane lane_canonical read_collect)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Inverse.ARM64 (childBase)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsFp6Neg (Coefficients fullRegion readFp6)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice)
open Crypto.BlsFp6Mul (fromFp6)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.BlsFp6Sub.ARM64 (Boundary table resultAddr leftAddr rightAddr laneAnswer program)
open Crypto.BlsFp6Sub (laneRegion prefix_frame read_written)

private theorem linked_pool (delta : Int) {base : Word} {s : Arm64.State}
    (pc : s.pc = childBase base delta)
    (linked : BitVec.ofInt 64 delta + BitVec.ofInt 64 BlsFp6Sub.arm64ReferenceDelta =
      BitVec.ofInt 64 arm64MulDelta + (BitVec.ofInt 64 BlsFp6Mul.arm64MulDelta +
        BitVec.ofNat 64 BlsFp2Mul.arm64ModulusOffset)) :
    BlsFp6Sub.ARM64.table s = pool base := by
  change (⟨s.pc + BitVec.ofInt 64 BlsFp6Sub.arm64ReferenceDelta, 48⟩ : Region) =
    ⟨base + BitVec.ofInt 64 arm64MulDelta + BitVec.ofInt 64 BlsFp6Mul.arm64MulDelta +
      BitVec.ofNat 64 BlsFp2Mul.arm64ModulusOffset + 0#64, 48⟩
  rw [pc]
  simp only [childBase, BitVec.add_zero, BitVec.add_assoc, linked]

set_option maxRecDepth 40000 in
theorem boundary {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (dst : Destination) (a b : Operand)
    (here : Entered base c.cpu s ⟨dst, .subtract a b⟩ offset) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical)
    (cb : (readFp6 s.mem ((layout c.cpu).address b.group b.index)).canonical)
     :
    Boundary s := by
  have dstAt : resultAddr s = (layout c.cpu).address dst.group dst.index := here.argument0 (.target dst) rfl
  have leftAt : leftAddr s = (layout c.cpu).address a.group a.index := here.argument1 (.source a) rfl
  have rightAt : rightAddr s = (layout c.cpu).address b.group b.index := here.argument2 (.source b) rfl
  have tableAt : table s = pool base := linked_pool arm64SubDelta
    here.pc (by decide +kernel)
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
  · rw [dstAt]; exact field_valid (valid_layout c) dst.group dst.index
  · rw [leftAt]; exact field_valid (valid_layout c) a.group a.index
  · rw [rightAt]; exact field_valid (valid_layout c) b.group b.index
  · rw [dstAt, leftAt]; exact aliases _ (valid_layout c) dst a
  · rw [dstAt, rightAt]; exact aliases _ (valid_layout c) dst b
  · rw [tableAt]; exact pool_valid c
  · rw [dstAt, tableAt]; exact pool_separate c dst
  · rw [tableAt]; exact pool_value c ctx
  · rw [tableAt]; exact pool_read c ctx
  · intro i; rw [leftAt]; exact lane_read c ctx a i
  · intro i; rw [rightAt]; exact lane_read c ctx b i
  · intro i; rw [dstAt]; exact lane_write c ctx dst i
  · intro i; rw [leftAt]; exact lane_canonical ca i
  · intro i; rw [rightAt]; exact lane_canonical cb i

set_option maxRecDepth 40000 in
set_option maxHeartbeats 4500000 in
theorem execute {base : Word} (c : Invocation base) {s : Arm64.State} {offset : Nat} (dst : Destination) (a b : Operand)
    (here : Entered base c.cpu s ⟨dst, .subtract a b⟩ offset) (ctx : Context base c.cpu s)
    (ca : (readFp6 s.mem ((layout c.cpu).address a.group a.index)).canonical)
    (cb : (readFp6 s.mem ((layout c.cpu).address b.group b.index)).canonical)
     :
    let out := runDecoded BlsFp6Sub.ARM64.code s
    ∃ events, ChildResult base c.cpu s out ⟨dst, .subtract a b⟩ events ∧
      Crypto.Poly1305.ARM64.Replay (imageAt base .subtract) s BlsFp6Sub.ARM64.code events out := by
  let entry := childBase base arm64SubDelta
  let bnd := boundary c dst a b here ctx ca cb
  obtain ⟨memory, ret, sp, status⟩ := BlsFp6Sub.ARM64.native s bnd
  have code : checkStraightLine BlsFp6Sub.ARM64.program 0 BlsFp6Sub.ARM64.code = true := by decide +kernel
  obtain ⟨events, path⟩ := fragment_replay code
    (show s.pc = entry + BitVec.ofNat 64 0 by simpa only [BitVec.add_zero] using here.pc)
    (ctx.loaded .subtract) (status.trans here.live)
  have regs := decoded_register_frame nativeSaved BlsFp6Sub.ARM64.code s (by decide +kernel)
  have observed : Crypto.Poly1305.ARM64.Replay (imageAt base .subtract) s BlsFp6Sub.ARM64.code events
      (runDecoded BlsFp6Sub.ARM64.code s) := path
  refine ⟨events, ⟨replay_linked (routine := Image.subtract) path (checkStraightLine_permitted code),
    ⟨?_, ?_⟩, ret, status.trans here.live, sp, registers regs⟩, observed⟩
  · have dstAt : resultAddr s = (layout c.cpu).address dst.group dst.index := here.argument0 (.target dst) rfl
    have leftAt : leftAddr s = (layout c.cpu).address a.group a.index := here.argument1 (.source a) rfl
    have rightAt : rightAddr s = (layout c.cpu).address b.group b.index := here.argument2 (.source b) rfl
    change (readFp6 (BlsFp6Sub.ARM64.execute s).mem ((layout c.cpu).address dst.group dst.index)).values =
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
    have dstAt : resultAddr s = (layout c.cpu).address dst.group dst.index := here.argument0 (.target dst) rfl
    exact prefix_frame _ _ _ bnd.destination 6 p (dstAt.symm ▸ noWrite)

end Crypto.BlsFp12Inverse.ARM64.Sub
