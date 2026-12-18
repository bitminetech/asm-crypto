import Proofs.BlsHashToG2Point.Operands
import Proofs.BlsHashToG2Point.ARMArguments

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.ARM64.Stages

open Arm64 (State)

def site : (i : Phase) → 0 < i.remaining → CallSite
  | .field0, _ => .field0
  | .field1, _ => .field1
  | .field2, _ => .field2
  | .field3, _ => .field3
  | .swu0, _ => .swu0
  | .swu1, _ => .swu1
  | .iso0, _ => .iso0
  | .iso1, _ => .iso1
  | .add, _ => .add
  | .clear, _ => .clear
  | .success, h => False.elim ((Nat.lt_irrefl 0) h)
  | .failure, h => False.elim ((Nat.lt_irrefl 0) h)

def position : Phase → Nat
  | .field0 => CallSite.field0.start
  | .field1 => CallSite.field1.start
  | .field2 => CallSite.field2.start
  | .field3 => CallSite.field3.start
  | .swu0 => CallSite.swu0.start
  | .swu1 => CallSite.swu1.start
  | .iso0 => CallSite.iso0.start
  | .iso1 => CallSite.iso1.start
  | .add => CallSite.add.start
  | .clear => CallSite.clear.start
  | .success => 216
  | .failure => 220

variable {l : Layout} {i : Phase} {s t : Arm64.State}

theorem site_position (live : 0 < i.remaining) : (site i live).start = position i := by
  cases i <;> first | rfl | exact False.elim ((Nat.lt_irrefl 0) live)

theorem ordinary_link (live : 0 < i.remaining) (a : i ≠ .swu0) (b : i ≠ .swu1) :
    (site i live).offset + 4 = position (i.advance l) := by
  cases i <;> first | rfl | contradiction

theorem prepared_operands (live : 0 < i.remaining)
    (args : Prepared (site i live) s t)
    (work : s.readReg64 .x21 = l.work.base) (point : s.readReg64 .x22 = l.point) :
    i.Operands l (t.readReg64 .x0) (t.readReg64 .x1) (t.readReg64 .x2) := by
  rw [args.first,args.second,args.third]
  cases i <;> try exact False.elim ((Nat.lt_irrefl 0) live)
  all_goals
    simp only [site,CallSite.first,CallSite.second,CallSite.third,Phase.Operands,work]
    exact ⟨rfl,by first | rfl | exact ⟨rfl,rfl⟩ | exact ⟨rfl,point⟩⟩

#print axioms site_position
#print axioms ordinary_link
#print axioms prepared_operands

end Crypto.BlsHashToG2Point.ARM64.Stages
