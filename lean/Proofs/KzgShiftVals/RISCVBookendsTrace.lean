import Proofs.KzgShiftVals.RISCVStart
import Proofs.KzgShiftVals.RISCVLoopTrace
import Proofs.KzgShiftVals.RISCVFinish

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Poly1305.RISCV64 (Op execute observations PublicFlow publicPath public_path)
open Crypto.X25519.Add.RISCV64 (execute_append scalar)
open Crypto.BlsG1Neg.RISCV64 (copyIterations)
open Crypto.Kzg.ShiftVals.RISCV64.Frame (restoreLoads)
open Crypto.Kzg.FrFromU64.RISCV64 (epilogue saved)

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons head rest ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

private theorem run_prefix (s : CPU) : execute preludeOps s = located (entered s) := by
  rw [preludeOps, execute_append, enter_effect]
  rfl

private def seedCode : List Op := copyIterations 4 ++ startIndex

private theorem seed_trace (s : CPU) :
    startTrace s = observations preludeOps s ++ observations seedCode (located (entered s)) := by
  rw [seedCode, observations_append]
  rfl

theorem start_public {base : Addr} {c d : Invocation base} (same : SamePublic c d) :
    startTrace c.cpu = startTrace d.cpu := by
  have flow : PublicFlow [0#5, 2#5, 10#5, 11#5, 12#5] c.cpu d.cpu := by
    refine ⟨c.pc.trans d.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact same.stack
    · exact same.values
    · exact c.count.trans ((congrArg (BitVec.ofNat 64) same.n).trans d.count.symm)
    · exact same.factor
  obtain ⟨endRegs, checked⟩ := Option.isSome_iff_exists.mp
    (show (publicPath preludeOps [0#5, 2#5, 10#5, 11#5, 12#5]).isSome = true by decide +kernel)
  have steps := (public_path checked flow).1
  let a := located (entered c.cpu)
  let b := located (entered d.cpu)
  have first := enter_fields c.cpu
  have second := enter_fields d.cpu
  have left := locate_fields (first.pc.trans (by rw [c.pc]))
  have right := locate_fields (second.pc.trans (by rw [d.pc]))
  have found : PublicFlow [0#5, 7#5, 29#5, 30#5] a b := by
    refine ⟨(left.pc.trans (congrArg (· + 16#64) (first.pc.trans
      ((congrArg (· + 34#64) flow.pc).trans second.pc.symm)))).trans right.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact left.count.trans right.count.symm
    · exact left.source.trans right.source.symm
    · exact left.destination.trans (first.stack.trans ((congrArg (· - 144#64) same.stack).trans
        (second.stack.symm.trans right.destination.symm)))
  obtain ⟨after, certificate⟩ := Option.isSome_iff_exists.mp
    (show (publicPath seedCode [0#5, 7#5, 29#5, 30#5]).isSome = true by decide +kernel)
  have secondPart := (public_path certificate found).1
  rw [seed_trace, seed_trace, steps, secondPart]

private theorem return_public {s t : CPU} (pc : s.pc = t.pc) (stack : s.reg 2#5 = t.reg 2#5) :
    observations epilogue s = observations epilogue t := by
  let body := restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 144) 2]
  let ret := scalar .ret 2
  have parts : epilogue = body ++ [ret] := by
    simp only [body, ret, epilogue, restoreLoads, List.append_assoc, List.singleton_append]
  obtain ⟨out, certificate⟩ := Option.isSome_iff_exists.mp
    (show (publicPath body [2#5]).isSome = true by decide +kernel)
  have start : PublicFlow [2#5] s t := ⟨pc, fun r mem => List.mem_singleton.mp mem ▸ stack⟩
  have proof := public_path certificate start
  rw [parts, observations_append body [ret] s, observations_append body [ret] t, proof.1]
  have event (p : CPU) : observations [ret] p = [[.fetch p.pc 2]] := rfl
  rw [event, event, proof.2.pc]

theorem finish_public {base : Addr} {c d : Invocation base} {s t : CPU}
    (same : SamePublic c d) (left : LoopAt c s c.n) (right : LoopAt d t d.n) :
    finishTrace s = finishTrace t := by
  have right' : LoopAt d t c.n := same.n.symm ▸ right
  have flow := loop_public same left right'
  have after : observations testIndex s = observations testIndex t ∧
      PublicFlow loopRegisters (tested s) (tested t) := public_path (by decide +kernel) flow
  simp only [finishTrace, after.1, return_public after.2.pc (after.2.regs 2#5 (by decide))]

end Crypto.Kzg.ShiftVals.RISCV64
