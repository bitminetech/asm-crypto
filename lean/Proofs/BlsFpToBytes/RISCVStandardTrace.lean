import Proofs.BlsFpToBytes.RISCVStandardSchedule
import Proofs.BlsFpCanonical.RISCVStandardEqual

namespace Crypto.BlsFpToBytes.RISCV64.StandardCall

open Crypto.BlsFpToBytes.Standard
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (Op PublicFlow publicPath public_path observations execute)
open Crypto.BlsFpCanonical.RISCV64.StandardCall (frameBase restoreLoads saved epilogue)
open Crypto.X25519.Add.RISCV64 (scalar)

def SamePublic {base : Addr} (a b : Invocation base) : Prop :=
  a.cpu.reg 2#5 = b.cpu.reg 2#5 ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧ a.cpu.reg 1#5 = b.cpu.reg 1#5

private theorem entry_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b) :
    observations transfer a.cpu = observations transfer b.cpu := by
  have checked : (publicPath transfer [0#5, 1#5, 2#5, 10#5, 11#5]).isSome = true := by decide +kernel
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp checked
  have start : PublicFlow [0#5, 1#5, 2#5, 10#5, 11#5] a.cpu b.cpu := by
    refine ⟨a.pc.trans b.pc.symm, ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl
    · exact (Crypto.RISCV64.reg_zero a.cpu).trans (Crypto.RISCV64.reg_zero b.cpu).symm
    · exact same.2.2.2
    · exact same.1
    · exact same.2.1
    · exact same.2.2.1
  exact (public_path cert start).1

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons head rest ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

set_option maxRecDepth 13000 in
private theorem exit_trace (s t : CPU) (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (output : s.reg 9#5 = t.reg 9#5) : observations afterCall s = observations afterCall t := by
  let body := encodeCode ++ (restoreLoads saved.zipIdx ++ [scalar (.addi 2 2 160) 2])
  let ret := scalar .ret 2
  have split : afterCall = body ++ [ret] := by
    simp only [body, ret, afterCall, epilogue, restoreLoads, List.append_assoc, List.singleton_append]
  have check : (publicPath body [2#5, 9#5]).isSome = true := by decide +kernel
  obtain ⟨_, cert⟩ := Option.isSome_iff_exists.mp check
  have start : PublicFlow [2#5, 9#5] s t := by
    refine ⟨pc, ?_⟩
    intro r seen
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl
    · exact sp
    · exact output
  have after := public_path cert start
  rw [split, observations_append body [ret] s, observations_append body [ret] t, after.1]
  have event (u : CPU) : observations [ret] u = [[.fetch u.pc 2]] := rfl
  rw [event, event, after.2.pc]

set_option maxRecDepth 14000 in
theorem public_trace {base : Addr} {a b : Invocation base} (same : SamePublic a b)
    {a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ b₃ b₄ : List (List Access)}
    (left : Path a a₀ a₁ a₂ a₃ a₄) (right : Path b b₀ b₁ b₂ b₃ b₄) :
    events a₀ a₁ a₂ a₃ a₄ = events b₀ b₁ b₂ b₃ b₄ := by
  have sp : frameBase a.cpu = frameBase b.cpu := congrArg (· - 160#64) same.1
  have first := left.start.observations_eq.trans ((entry_trace same).trans right.start.observations_eq.symm)
  have childPublic : Crypto.BlsFpCanonical.RISCV64.StandardCall.SamePublic a.child b.child :=
    ⟨a.ready.sp.trans (sp.trans b.ready.sp.symm),
      a.ready.input.trans (same.2.1.trans b.ready.input.symm),
      a.ready.output.trans (sp.trans b.ready.output.symm), a.ready.link.trans b.ready.link.symm⟩
  have child := Crypto.BlsFpCanonical.RISCV64.StandardCall.same_trace childPublic left.child right.child
  obtain ⟨pca, spa, outa⟩ := a.child_return left.result
  obtain ⟨pcb, spb, outb⟩ := b.child_return right.result
  have suffix := exit_trace (childFinish a) (childFinish b) (pca.trans pcb.symm)
    (spa.trans (sp.trans spb.symm)) (outa.trans (same.2.2.1.trans outb.symm))
  have last := left.exit.observations_eq.trans (suffix.trans right.exit.observations_eq.symm)
  unfold events
  rw [first, last]
  calc
    b₀ ++ a₁ ++ a₂ ++ a₃ ++ b₄ = b₀ ++ (a₁ ++ a₂ ++ a₃) ++ b₄ := by simp only [List.append_assoc]
    _ = b₀ ++ (b₁ ++ b₂ ++ b₃) ++ b₄ := congrArg (fun xs => b₀ ++ xs ++ b₄) child
    _ = _ := by simp only [List.append_assoc]

end Crypto.BlsFpToBytes.RISCV64.StandardCall
