import Proofs.Secp256k1LiftX.Operands

namespace Crypto.Secp256k1.LiftX

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)
open Crypto.Baseline (Region)

variable {d : Storage} {m old initial saved : Arm64.Memory}

structure Storage.Prepared (d : Storage) (m : Arm64.Memory) (x : Nat) (i : CallIndex) : Prop where
  constants : d.Constants m
  leftWord : (readLimbs m (d.work.slot (plan i).left).base).value = left x i
  rightWord : (readLimbs m (d.operand (plan i).right).base).value = right x i
  leftBound : left x i < prime
  rightBound : right x i < prime

theorem Storage.prepare (h : d.Valid) (constants : d.Constants old)
    (same : ∀ p, ¬d.nested.Contains p → m.cells p = old.cells p)
    {x : Nat} {i : CallIndex} (known : d.work.Holds old (before x i)) :
    d.Prepared m x i := by
  have onlyStack : d.Unchanged m old := fun p out _ => same p (fun hit => out (h.nested p hit))
  obtain ⟨⟨lv,lb⟩,⟨rv,rb⟩⟩ := constants.operands known
  have keep (r : Region) (valid : r.Valid) (width : r.bytes = 32) (apart : d.nested.Disjoint r) :
      readLimbs m r.base = readLimbs old r.base := by
    have eq := read_limbs_on valid (fun p a => same p (fun b => apart p ⟨b,a⟩)) 0 (by rw [width])
    simpa using eq
  refine ⟨onlyStack.transfer h constants,?_,?_,lb,rb⟩
  · rw [keep _ (h.work.slot _) rfl (h.nestedSlot _),lv]
  · rw [keep _ (h.operand _) (h.width _) (h.nestedOperand _),rv]

theorem Storage.completed (h : d.Valid) (x : Nat) (i : CallIndex) (frame : d.Frame old initial saved)
    (values : d.work.Holds old (before x i)) (modified : d.Modifies m old (plan i).result)
    (value : (d.work.words m (plan i).result).value = compute (plan i).op (left x i) (right x i)) :
    d.Frame m initial saved ∧ d.work.Holds m (afterCall x i) :=
  ⟨frame.update h modified,modified.completed h i x values value⟩

end Crypto.Secp256k1.LiftX
