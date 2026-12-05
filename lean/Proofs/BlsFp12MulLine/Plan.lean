import Proofs.BlsFp12MulLine.Sparse

namespace Crypto.BlsFp12MulLine

open EthLib.Cryptography.Bls (Fp2 Fp6 Fp12)

inductive Destination where
  | accumulator (i : Fin 6)
  | scratch (i : Fin 14)
  deriving DecidableEq

inductive Operand where
  | writable (slot : Destination)
  | line (i : Fin 3)
  deriving DecidableEq

inductive Fp6Slot where
  | accumulator (i : Fin 2)
  | scratch (i : Fin 3)
  deriving DecidableEq

def Fp6Slot.coefficient (a : Fp6Slot) (i : Fin 3) : Destination :=
  match a with
  | .accumulator j => .accumulator ⟨3 * j.val + i.val, by omega⟩
  | .scratch j => .scratch ⟨3 * j.val + i.val, by omega⟩

def Destination.offset : Destination → Nat
  | .accumulator i => 96 * i.val
  | .scratch i => 96 * i.val

def Operand.offset : Operand → Nat
  | .writable slot => slot.offset
  | .line i => 96 * i.val

def Fp6Slot.operand (a : Fp6Slot) (i : Fin 3) : Operand := .writable (a.coefficient i)

inductive Op2 where
  | multiply (a b : Operand)
  | add (a b : Operand)
  | subtract (a b : Operand)
  | twist (a : Operand)

inductive Op6 where
  | add (a b : Fp6Slot)
  | subtract (a b : Fp6Slot)
  | rotate (a : Fp6Slot)

inductive Site where
  | fp2 (output : Destination) (op : Op2)
  | fp6 (output : Fp6Slot) (op : Op6)

def temporary (i : Fin 14) : Operand := .writable (.scratch i)

def mulBy01 (out a : Fp6Slot) (c0 c1 : Operand) : List Site :=
  [.fp2 (.scratch 10) (.multiply (a.operand 0) c0),
   .fp2 (.scratch 11) (.multiply (a.operand 1) c1),
   .fp2 (.scratch 12) (.add (a.operand 0) (a.operand 1)),
   .fp2 (.scratch 13) (.add c0 c1),
   .fp2 (.scratch 12) (.multiply (temporary 12) (temporary 13)),
   .fp2 (.scratch 12) (.subtract (temporary 12) (temporary 10)),
   .fp2 (out.coefficient 1) (.subtract (temporary 12) (temporary 11)),
   .fp2 (.scratch 13) (.multiply (a.operand 2) c1),
   .fp2 (.scratch 13) (.twist (temporary 13)),
   .fp2 (out.coefficient 0) (.add (temporary 10) (temporary 13)),
   .fp2 (.scratch 13) (.multiply (a.operand 2) c0),
   .fp2 (out.coefficient 2) (.add (temporary 13) (temporary 11))]

def plan : List Site :=
  mulBy01 (.scratch 0) (.accumulator 0) (.line 0) (.line 1) ++
  [.fp2 (.scratch 4) (.multiply (.writable (.accumulator 3)) (.line 2)),
   .fp2 (.scratch 5) (.multiply (.writable (.accumulator 4)) (.line 2)),
   .fp2 (.scratch 3) (.multiply (.writable (.accumulator 5)) (.line 2)),
   .fp2 (.scratch 3) (.twist (temporary 3)),
   .fp6 (.scratch 2) (.add (.accumulator 0) (.accumulator 1)),
   .fp2 (.scratch 9) (.add (.line 1) (.line 2))] ++
  mulBy01 (.accumulator 1) (.scratch 2) (.line 0) (temporary 9) ++
  [.fp6 (.accumulator 1) (.subtract (.accumulator 1) (.scratch 0)),
   .fp6 (.accumulator 1) (.subtract (.accumulator 1) (.scratch 1)),
   .fp6 (.scratch 1) (.rotate (.scratch 1)),
   .fp6 (.accumulator 0) (.add (.scratch 0) (.scratch 1))]

structure Values where
  accumulator : Fin 6 → Fp2
  line : Fin 3 → Fp2
  scratch : Fin 14 → Option Fp2

def Values.read (s : Values) : Operand → Option Fp2
  | .writable (.accumulator i) => some (s.accumulator i)
  | .writable (.scratch i) => s.scratch i
  | .line i => some (s.line i)

def Values.store (s : Values) (val : Fp2) : Destination → Values
  | .accumulator i => { s with accumulator := fun j => if j = i then val else s.accumulator j }
  | .scratch i => { s with scratch := fun j => if j = i then some val else s.scratch j }

def Values.read6 (s : Values) (a : Fp6Slot) : Option Fp6 :=
  Fp6.mk <$> s.read (a.operand 0) <*> s.read (a.operand 1) <*> s.read (a.operand 2)

def Values.store6 (s : Values) (val : Fp6) (out : Fp6Slot) : Values :=
  ((s.store val.c0 (out.coefficient 0)).store val.c1 (out.coefficient 1)).store val.c2 (out.coefficient 2)

def Op2.eval (s : Values) : Op2 → Option Fp2
  | .multiply a b => (· * ·) <$> s.read a <*> s.read b
  | .add a b => (· + ·) <$> s.read a <*> s.read b
  | .subtract a b => (· - ·) <$> s.read a <*> s.read b
  | .twist a => Fp2.mulByOnePlusI <$> s.read a

def Op6.eval (s : Values) : Op6 → Option Fp6
  | .add a b => (· + ·) <$> s.read6 a <*> s.read6 b
  | .subtract a b => (· - ·) <$> s.read6 a <*> s.read6 b
  | .rotate a => Fp6.mulByV <$> s.read6 a

def Site.apply (s : Values) : Site → Option Values
  | .fp2 dst op => (fun r => s.store r dst) <$> op.eval s
  | .fp6 dst op => (fun r => s.store6 r dst) <$> op.eval s

def Values.output (s : Values) : Fp12 :=
  ⟨⟨s.accumulator 0, s.accumulator 1, s.accumulator 2⟩,
   ⟨s.accumulator 3, s.accumulator 4, s.accumulator 5⟩⟩

private def mul01Native (a : Fp6) (b0 b1 : Fp2) : Fp6 :=
  let t0 := a.c0 * b0
  let t1 := a.c1 * b1
  ⟨t0 + (a.c2 * b1).mulByOnePlusI, (a.c0 + a.c1) * (b0 + b1) - t0 - t1, a.c2 * b0 + t1⟩

private theorem mul01_native (a : Fp6) (b0 b1 : Fp2) :
    mul01Native a b0 b1 = a.mulBy01 b0 b1 := by
  simp only [mul01Native, Fp6.mulBy01]
  rw [fp2_add_comm (a.c0 * b0) (a.c2 * b1).mulByOnePlusI]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
private theorem complete_plan (initial : Values) :
    Values.output <$> plan.foldlM Site.apply initial =
      let a := initial.output
      let c0 := initial.line 0
      let c2 := initial.line 1
      let c3 := initial.line 2
      let t0 := mul01Native a.c0 c0 c2
      let t1 := a.c1.mulBy1 c3
      some ⟨t0 + t1.mulByV, mul01Native (a.c0 + a.c1) c0 (c2 + c3) - t0 - t1⟩ := rfl

theorem plan_reference (initial : Values) :
    Values.output <$> plan.foldlM Site.apply initial =
      some (Fp12.mul initial.output
        ⟨⟨initial.line 0, initial.line 1, EthLib.Cryptography.Fp2.zero⟩, ⟨EthLib.Cryptography.Fp2.zero, initial.line 2, EthLib.Cryptography.Fp2.zero⟩⟩) := by
  rw [complete_plan, sparse_product]
  simp only [mul01_native]

end Crypto.BlsFp12MulLine
