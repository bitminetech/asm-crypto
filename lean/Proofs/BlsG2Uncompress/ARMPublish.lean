import Proofs.BlsG2Uncompress.ARMStoreZ
import Proofs.BlsG2Uncompress.ARMChoose

set_option maxRecDepth 22000
set_option maxHeartbeats 3000000

namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG2Double (readPoint)
open Crypto.HMACSHA256.ARM64 (frameMem)

variable {base : Address} {s : State} {x : Element} {y : Nat × Nat}

structure Published (base : Address) (origin current : State) (x : Element) (y : Nat × Nat) (ip : Nat) : Prop where
  cursor : Cursor base origin current ip
  context : Context base origin current
  saved : ∀ p, (saveArea origin).Contains p → current.mem.cells p = (frameMem origin 96#64).cells p
  frame : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → current.mem.cells p = origin.mem.cells p
  root : (readFp2 current.mem (yArea origin).base).bytes = packed y
  canonicalY : BlsG2Neg.ValidCoordinate (packed y)
  point : readPoint current.mem (output origin).base = ⟨x, packed y, one⟩

def publishEvents (base : Address) (origin : State) (y : Nat × Nat) :=
  let sp := workingStack origin
  (zEvents base sp ++ pointCopyEvents (base + 0x218#64) sp (output origin).base) ++
    signCompareEvents (base + 0x2b0#64) sp (matchSign origin y)

theorem publish_length (base : Address) (origin : State) (y : Nat × Nat) :
    (publishEvents base origin y).length = 55 := by rfl

theorem publish_same {a b : State} (same : SamePublic a b) (base : Address) (y : Nat × Nat) :
    publishEvents base a y = publishEvents base b y := by
  have sp : workingStack a = workingStack b := congrArg (· - 496#64) same.stack
  simp only [publishEvents, matchSign, sp, same.outputAddress, same_wire_header same]

theorem publish (c : Invocation base) (h : SignedPoint base c.cpu s x y) :
    ∃ out, LinkedExecution (imageAt base) s (publishEvents base c.cpu y) out ∧
      Published base c.cpu out x y (if matchSign c.cpu y then 0x2cc else 0x2c0) := by
  obtain ⟨u, runZ, z⟩ := store_z c h.cursor h.context
  obtain ⟨v, emit, stored⟩ := emit_point_traced c z.cursor z.context
  have ctx := z.context.advance emit
    (fun p a => stored.outside p (fun hit => c.separated p (.inl hit) (.inl a)))
    (fun p ⟨k,a⟩ => stored.outside p (fun hit => c.separated p (.inl hit) (.inr (.inr ⟨k,a⟩))))
  have onStack (p : Address) (f : (frame c.cpu).Contains p) : v.mem.cells p = u.mem.cells p :=
    stored.outside p (fun a => c.stackOutput p ⟨f,a⟩)
  have xSame : readFp2 u.mem (xArea c.cpu).base = readFp2 s.mem (xArea c.cpu).base := by
    apply read_pair_same (local_valid c 1328 96 (by decide))
    intro p hp
    exact z.keep p (fun a => local_disjoint c 1328 96 1520 48 (by decide) (by decide) p ⟨hp,a⟩)
      (fun b => local_disjoint c 1328 96 1568 48 (by decide) (by decide) p ⟨hp,b⟩)
  have ySame : readFp2 u.mem (yArea c.cpu).base = readFp2 s.mem (yArea c.cpu).base := by
    apply read_pair_same (local_valid c 1424 96 (by decide))
    intro p hp
    exact z.keep p (fun a => local_disjoint c 1424 96 1520 48 (by decide) (by decide) p ⟨hp,a⟩)
      (fun b => local_disjoint c 1424 96 1568 48 (by decide) (by decide) p ⟨hp,b⟩)
  have yKept : readFp2 v.mem (yArea c.cpu).base = readFp2 u.mem (yArea c.cpu).base :=
    read_pair_same (local_valid c 1424 96 (by decide))
      (fun p a => onStack p (local_inside c 1424 96 (by decide) a))
  have sign : v.mem.read64 (signArea c.cpu).base = BlsFp2SignBit.reference (packed y).c0 (packed y).c1 := by
    have unchanged := word_of_same_cells (signArea c.cpu) (local_valid c 1712 8 (by decide)) 0 (Nat.le_refl 8)
      (fun p hp => (onStack p (local_inside c 1712 8 (by decide) hp)).trans (z.keep p
        (fun a => local_disjoint c 1520 48 1712 8 (by decide) (by decide) p ⟨a,hp⟩)
        (fun b => local_disjoint c 1568 48 1712 8 (by decide) (by decide) p ⟨b,hp⟩)))
    simpa using unchanged.trans (by simpa using h.sign :
      s.mem.read64 ((signArea c.cpu).base + BitVec.ofNat 64 0) = _)
  obtain ⟨choose, cursor, mem⟩ := choose_sign_traced c stored.cursor ctx
  have choice := sign_branch_value stored.cursor y sign
  rw [choice] at cursor choose
  have after := ctx.advance choose
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) mem)
  have path := (runZ.append emit).append choose
  rw [z.cursor.pc, z.cursor.stack, z.cursor.outputPointer, stored.cursor.pc, stored.cursor.stack] at path
  refine ⟨_, path, ⟨cursor, after, ?_, ?_, ?_, h.canonicalY, ?_⟩⟩
  · intro p saved
    rw [mem, onStack p (local_inside c 1728 96 (by decide) saved)]
    exact (z.keep p (fun a => local_disjoint c 1520 48 1728 96 (by decide) (by decide) p ⟨a,saved⟩)
      (fun b => local_disjoint c 1568 48 1728 96 (by decide) (by decide) p ⟨b,saved⟩)).trans (h.saved p saved)
  · intro p off away
    rw [mem, stored.outside p away]
    exact (z.keep p (fun a => off (local_inside c 1520 48 (by decide) a))
      (fun b => off (local_inside c 1568 48 (by decide) b))).trans (h.frame p off)
  · rw [mem, yKept, ySame, h.root]
  · rw [mem, stored.value, readPoint, ← y_base, ← z_base, ← x_base, xSame, ySame, h.value, h.root, z.z]

#print axioms publish_length
#print axioms publish_same
#print axioms publish

end Crypto.BlsG2Uncompress.ARM64
