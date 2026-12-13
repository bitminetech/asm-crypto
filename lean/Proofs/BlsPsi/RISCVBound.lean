import Proofs.BlsPsi.RISCVWholePublic

namespace Crypto.BlsPsi.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.BlsFp2Mul.RISCV64 (loopTrace)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

private theorem loop_length (s : CPU) (n : Nat) : (loopTrace s n).length = 6*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [loopTrace,List.length_append,observations_length,ih]; simp [copyLoop,Nat.mul_succ]

private theorem scan_length (pc ptr : Addr) (n : Nat) : (Crypto.BlsPsi2.RISCV64.scanSchedule pc ptr n).length = 5*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Crypto.BlsPsi2.RISCV64.scanSchedule,List.length_append,ih]
    simp [Crypto.BlsPsi2.RISCV64.scanEvents,Nat.mul_succ]

theorem affine_prefix_bound (s : CPU) : (affineTrace s).length ≤ 128 := by
  simp only [affineTrace,headMaskTrace,headTrace,List.length_append,observations_length,scan_length,List.length_cons,List.length_nil]
  decide

def coordinateBound : Nat := 64+Neg.code.length+Crypto.BlsFp2MulStandard.RISCV64.traceCount

theorem coordinate_bound {base : Addr} {c : Invocation base} {s t : CPU} {y : Bool} {neg mul}
    (execution : CoordinateExecution c y s t neg mul) :
    (coordinateTrace y s neg mul).length ≤ coordinateBound := by
  obtain ⟨inner,_,seen⟩ := execution.multiplyCall
  have n : neg.length = Neg.code.length := by rw [execution.negateTrace,observations_length]
  have m : mul.length = Crypto.BlsFp2MulStandard.RISCV64.traceCount := by
    rw [seen,Crypto.BlsFp2MulStandard.RISCV64.trace_count]
  simp only [coordinateTrace,realCopyTrace,List.length_append,observations_length,loop_length,n,m,coordinateBound]
  have wrapperSize : (copyArgs y).length+36+(negPacket y).length+(mulPacket y).length ≤ 64 := by
    cases y <;> decide
  omega

theorem coordinates_bound {base : Addr} {c : Invocation base} {a t : CPU} {events}
    (run : CoordinateRun c a t events) : events.length ≤ 2+2*coordinateBound := by
  obtain ⟨m,xn,xm,yn,ym,x,_,y,eq⟩ := run.middle
  rw [eq]
  have xBound := coordinate_bound x
  have yBound := coordinate_bound y
  simp only [List.length_append,observations_length,show multiplierSetup.length = 2 from rfl]
  omega

private theorem select_length (pc old src dst : Addr) (n : Nat) :
    (selectionSchedule pc old src dst n).length = 11*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [selectionSchedule,List.length_append,ih]; simp [events,Nat.mul_succ]

private theorem zero_length (pc dst : Addr) (n : Nat) : (zeroSchedule pc dst n).length = 4*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [zeroSchedule,List.length_append,ih]; simp [zeroEvents,Nat.mul_succ]

theorem tail_bound (s : CPU) : (tailTrace s).length ≤ 512 := by
  simp only [tailTrace,normalizeTrace,List.length_append,observations_length,select_length,zero_length,loop_length]
  decide

def instructionBound : Nat :=
  128 + Crypto.BlsG2Affine.RISCV64.instructionBound + (2+2*coordinateBound) + 512

end Crypto.BlsPsi.RISCV64
