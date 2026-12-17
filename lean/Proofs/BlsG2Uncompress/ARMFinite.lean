import Proofs.BlsG2Uncompress.ARMNegPair

set_option maxRecDepth 20000
set_option maxHeartbeats 2100000
namespace Crypto.BlsG2Uncompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Neg (Point)
open Crypto.HMACSHA256.ARM64 (savedRegister)

variable {base : Address} {s t : State} {x : Element} {y : Nat × Nat}

structure Accepted {base : Address} (c : Invocation base) (out : State) (value : Point) : Prop where
  status : out.readReg64 .x0 = 0#64
  returns : out.pc = c.cpu.readReg64 .lr
  stack : out.sp = c.cpu.sp
  regs : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)
  running : out.status = .Running
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p
  point : BlsG2Double.readPoint out.mem (output c.cpu).base = value

def okEvents (base : Address) (s : State) :=
  returnEvents (base + 0x2cc#64) (workingStack s) (s.readReg64 .lr)

theorem returned_ok (c : Invocation base) {v : Point} (h : ReadyReturn base c.cpu s v) :
    ∃ out, LinkedExecution (imageAt base) s (okEvents base c.cpu) out ∧ Accepted c out v := by
  obtain ⟨path, r⟩ := exit_call_traced c .success h.cursor h.context h.saved
  rw [h.cursor.pc, h.cursor.stack] at path
  refine ⟨_, path, ⟨r.value, r.pc, r.stack, r.saved, r.live, ?_, ?_⟩⟩
  · rw [r.memory]; exact h.frame
  · rw [r.memory]; exact h.point

theorem paired_ok (a b : Invocation base) (same : SamePublic a.cpu b.cpu) {v : Point}
    (ha : ReadyReturn base a.cpu s v) (hb : ReadyReturn base b.cpu t v) :
    ∃ sa sb ev, ev.length ≤ 9 ∧ LinkedExecution (imageAt base) s ev sa ∧
      LinkedExecution (imageAt base) t ev sb ∧ Accepted a sa v ∧ Accepted b sb v := by
  obtain ⟨_, ea, ra⟩ := returned_ok a ha
  obtain ⟨_, eb, rb⟩ := returned_ok b hb
  have equal : okEvents base a.cpu = okEvents base b.cpu := by
    rw [okEvents, okEvents, same.returnAddress, workingStack, workingStack, same.stack]
  rw [← equal] at eb
  exact ⟨_, _, okEvents base a.cpu, Nat.le_refl 9, ea, eb, ra, rb⟩

def finished (s : State) (x : Element) (y : Nat × Nat) :=
  Crypto.BlsG2Uncompress.finish (UInt8.ofBitVec (wireHeader s)) x y

theorem after_publish (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : Published base a.cpu s x y (if matchSign a.cpu y then 0x2cc else 0x2c0))
    (hb : Published base b.cpu t x y (if matchSign b.cpu y then 0x2cc else 0x2c0)) :
    ∃ sa sb ev, ev.length ≤ 72 ∧ LinkedExecution (imageAt base) s ev sa ∧
      LinkedExecution (imageAt base) t ev sb ∧
      Accepted a sa (finished a.cpu x y) ∧ Accepted b sb (finished a.cpu x y) := by
  have branch : matchSign b.cpu y = matchSign a.cpu y := by
    rw [matchSign, matchSign, same_wire_header same]
  rw [branch] at hb
  by_cases yes : matchSign a.cpu y = true
  · rw [if_pos yes] at ha hb
    have va : ReadyReturn base a.cpu s ⟨x, packed y, one⟩ := ⟨ha.cursor, ha.context, ha.saved, ha.frame, ha.point⟩
    have vb : ReadyReturn base b.cpu t ⟨x, packed y, one⟩ := ⟨hb.cursor, hb.context, hb.saved, hb.frame, hb.point⟩
    obtain ⟨_, _, _, n, ea, eb, ra, rb⟩ := paired_ok a b same va vb
    rw [finished, Crypto.BlsG2Uncompress.finish, if_pos (beq_iff_eq.mp yes)]
    exact ⟨_, _, _, n.trans (by decide), ea, eb, ra, rb⟩
  · rw [if_neg yes] at ha hb
    obtain ⟨_, _, _, n, ea, eb, ra, rb⟩ := paired_neg a b same ha hb
    obtain ⟨_, _, _, m, fa, fb, sa, sb⟩ := paired_ok a b same ra rb
    have diff : BlsFp2SignBit.reference (packed y).c0 (packed y).c1 ≠ signWord (UInt8.ofBitVec (wireHeader a.cpu)) :=
      fun eq => yes (beq_iff_eq.mpr eq)
    rw [finished, Crypto.BlsG2Uncompress.finish, if_neg diff]
    refine ⟨_, _, _, ?_, ea.append fa, eb.append fb, sa, sb⟩
    rw [List.length_append]
    exact Nat.add_le_add n m

theorem finite_reference_ok {s : State}
    (compressed : (wireHeader s).getLsbD 7 = true) (finite : (wireHeader s).getLsbD 6 = false)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding s) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding s) = some lo)
    (ok : BlsFp2Sqrt.reference (rhs ⟨lo, hi⟩) = some y) :
    reference (inputBytes s) = some (finished s ⟨lo,hi⟩ y) := by
  rw [ordinary_reference s compressed finite, high, low, finitePath, parsed_path, input_head]
  simp only [ok, Option.map_some]
  rfl

theorem paired_finite (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (compressed : (wireHeader a.cpu).getLsbD 7 = true) (finite : (wireHeader a.cpu).getLsbD 6 = false)
    {hi lo : FieldElement} (high : BlsFpFromBytes.reference (clearedEncoding a.cpu) = some hi)
    (low : BlsFpFromBytes.reference (lowEncoding a.cpu) = some lo)
    (ok : BlsFp2Sqrt.reference (rhs ⟨lo, hi⟩) = some y) :
    ∃ sa sb ev, ev.length ≤ signedBound + 55 + 72 ∧
      LinkedExecution (imageAt base) a.cpu ev sa ∧ LinkedExecution (imageAt base) b.cpu ev sb ∧
      Accepted a sa (finished a.cpu ⟨lo,hi⟩ y) ∧ Accepted b sb (finished a.cpu ⟨lo,hi⟩ y) := by
  obtain ⟨_, _, _, n, ea, eb, ra, rb⟩ := paired_through_sign a b same compressed finite high low ok
  obtain ⟨_, fa, pa⟩ := publish a ra
  obtain ⟨_, fb, pb⟩ := publish b rb
  obtain ⟨_, _, _, m, ga, gb, sa, sb⟩ := after_publish a b same pa pb
  rw [← publish_same same] at fb
  refine ⟨_, _, _, ?_, (ea.append fa).append ga, (eb.append fb).append gb, sa, sb⟩
  rw [List.length_append, List.length_append, publish_length]
  exact Nat.add_le_add (Nat.add_le_add_right n 55) m

#print axioms returned_ok
#print axioms paired_ok
#print axioms after_publish
#print axioms finite_reference_ok
#print axioms paired_finite

end Crypto.BlsG2Uncompress.ARM64
