import Proofs.BlsPsi.X86ADXWholePublic

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)

private theorem local_length (ops : List Instr) (s : Cpu) : (localTrace ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [localTrace,List.length_cons,ih]

private theorem scan_length (pc ptr : Val) (n : Nat) : (scanSchedule pc ptr n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [scanSchedule,List.length_append,ih]; simp [scanEvents,Nat.mul_succ]

theorem affine_prefix_bound (s : Cpu) : (affineTrace s).length ≤ 64 := by
  simp only [affineTrace,maskedTrace,headTrace,List.length_append,local_length,scan_length]
  change 42 ≤ 64; decide

private theorem neg_length {base : Val} {a : Crypto.Baseline.Authority} {s t : Cpu}
    {code : List Instr} {events : List Event}
    (path : Neg.Replay BlsFpNeg.StandardImage.x86Instructions base a s code events t) : events.length = code.length := by
  induction path with
  | nil => rfl
  | step _ _ _ _ _ _ ih => simp only [List.length_cons,ih]

def coordinateBound : Nat := 64+Neg.program.length+Mul.traceCount

theorem coordinate_bound {base : Val} {c : Invocation base} {s t : Cpu} {y : Bool} {neg mul}
    (execution : CoordinateExecution c y s t neg mul) :
    (coordinateTrace base y s neg mul).length ≤ coordinateBound := by
  obtain ⟨inner,_,seen⟩ := execution.multiplyCall
  have n := neg_length execution.negate
  have m := Mul.call_length seen
  simp only [coordinateTrace,negateTrace,multiplyTrace,List.length_append,List.length_cons,List.length_nil,
    local_length,n,m,coordinateBound,Mul.traceCount]
  have wrapperSize : (realCode y).length+((negateSetup y).length+1)+((multiplySetup y).length+1) ≤ 64 := by
    cases y <;> decide
  omega

theorem coordinates_bound {base : Val} {c : Invocation base} {a t : Cpu} {events}
    (run : CoordinateRun c a t events) : events.length ≤ 1+2*coordinateBound := by
  obtain ⟨m,xn,xm,yn,ym,x,_,y,eq⟩ := run.middle
  rw [eq]
  have xBound := coordinate_bound x
  have yBound := coordinate_bound y
  simp only [List.length_append,local_length,List.length_cons,List.length_nil]
  omega

private theorem select_length (pc old src dst : Val) (n : Nat) :
    (selectionSchedule pc old src dst n).length = 11*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectionSchedule,List.length_append,ih]; simp [selectionEvents,Nat.mul_succ]

private theorem normal_length (pc dst src : Val) (n : Nat) : (normalSchedule pc dst src n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [normalSchedule,List.length_append,ih]; simp [normaTrace,Nat.mul_succ]

private theorem clear_length (pc dst : Val) (n : Nat) : (clearSchedule pc dst n).length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [clearSchedule,List.length_append,ih]; simp [zerosTrace,Nat.mul_succ]

theorem tail_bound (s : Cpu) : (tailTrace s).length ≤ 512 := by
  simp only [tailTrace,normalizeTrace,List.length_append,List.length_cons,List.length_nil,local_length,
    select_length,normal_length,clear_length]
  decide +revert

def instructionBound : Nat :=
  64 + Crypto.BlsG2Affine.X86_64.instructionBound + (1+2*coordinateBound) + 512

end Crypto.BlsPsi.X86_64.ADX
