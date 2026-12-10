import Proofs.BlsFpFromBytes.RISCVStandardResult
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsFpMul.RISCVStandardTrace

namespace Crypto.BlsFpFromBytes.StandardRISCV64

open Crypto.BlsFpFromBytes.Standard
open Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.BlsFpCanonical.RISCV64 (frameBase restoreLoads saved epilogue)
open Crypto.BlsFpMul.RISCV64.StandardCall (SerialResult)

def SamePublic {base : Addr} (a b : Invocation base) : Prop :=
  a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5 ∧
    (a.valid ↔ b.valid)

theorem public_valid {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    a.valid ↔ b.valid := same.2.2.2.2

theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons head rest ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem before_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    observations beforeTest a.cpu = observations beforeTest b.cpu := by
  have checked : (publicPath (loadPrefix ++ locate) [0#5, 1#5, 2#5, 10#5, 11#5]).isSome = true := by decide +kernel
  obtain ⟨last, cert⟩ := Option.isSome_iff_exists.mp checked
  have start : PublicFlow [0#5, 1#5, 2#5, 10#5, 11#5] a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm, ?_⟩
    intro i used
    simp only [List.mem_cons, List.not_mem_nil, or_false] at used
    rcases used with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero a.cpu).trans (Crypto.RISCV64.reg_zero b.cpu).symm
    · exact same.2.2.2.1
    · exact same.1
    · exact same.2.1
    · exact same.2.2.1
  have pre := (public_path cert start).1
  have front (s : CPU) : execute (loadPrefix ++ locate) s = located s := by
    rw [execute_append, prefix_effect, locate_effect]
  have atPool : PublicFlow [29#5] (located a.cpu) (located b.cpu) := by
    refine ⟨by rw [located_pc, located_pc, a.pc, b.pc], ?_⟩
    intro r member
    obtain rfl := List.mem_singleton.mp member
    rw [located_pool, located_pool, a.pc, b.pc]
  have checkCompare : (publicPath compareLimbs [29#5]).isSome = true := by decide +kernel
  obtain ⟨finish, certCompare⟩ := Option.isSome_iff_exists.mp checkCompare
  have compare := (public_path certCompare atPool).1
  rw [beforeTest, observations_append (loadPrefix ++ locate) compareLimbs a.cpu,
    observations_append (loadPrefix ++ locate) compareLimbs b.cpu, front, front, pre, compare]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem mul_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    (one : CallReady a) (two : CallReady b) :
    observations Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (called a.cpu) =
      observations Crypto.BlsFpMul.RISCV64.StandardCall.stagedCode (called b.cpu) := by
  have stack : frameBase a.cpu = frameBase b.cpu := congrArg (· - 160#64) same.1
  apply Crypto.BlsFpMul.RISCV64.StandardCall.public_trace
  refine ⟨one.pc.trans two.pc.symm, ?_⟩
  intro i used
  simp only [Crypto.BlsFpMul.RISCV64.StandardCall.initialRegisters, List.mem_cons, List.not_mem_nil, or_false] at used
  rcases used with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact one.link.trans two.link.symm
  · exact one.sp.trans (stack.trans two.sp.symm)
  · exact one.left.trans (stack.trans two.left.symm)
  · exact one.right.trans two.right.symm
  · exact one.dst.trans (same.2.2.1.trans two.dst.symm)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1800000 in
theorem epilogue_trace (s t : CPU) (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations epilogue s = observations epilogue t := by
  let body := restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 160) 2]
  let ret := scalar .ret 2
  have split : epilogue = body ++ [ret] := by
    simp only [body, ret, epilogue, restoreLoads, List.append_assoc, List.singleton_append]
  have check : (publicPath body [2#5]).isSome = true := by decide +kernel
  obtain ⟨out, cert⟩ := Option.isSome_iff_exists.mp check
  have start : PublicFlow [2#5] s t := ⟨pc, fun r member => List.mem_singleton.mp member ▸ stack⟩
  have final := public_path cert start
  rw [split, observations_append body [ret] s, observations_append body [ret] t, final.1]
  have event (u : CPU) : observations [ret] u = [[.fetch u.pc 2]] := rfl
  rw [event, event, final.2.pc]



end Crypto.BlsFpFromBytes.StandardRISCV64
