import Proofs.BlsFpMul.RISCVStandardEntry
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsFpMul.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Reg)
open Crypto.Kzg.FrMul.RISCV64 (savedStack)
open Crypto.Poly1305.RISCV64 (Op PublicFlow execute observations publicPath public_path)

def initialRegisters : List Reg := [0, 1, 2, 10, 11, 12]
def runningRegisters : List Reg := [1, 2, 10, 12, 23]
def body : List Op := stagedCode.drop stagedEntry.length

private theorem shape : stagedCode = stagedEntry ++ body := by decide +kernel

set_option maxRecDepth 24000 in
private theorem entry_public : (publicPath stagedEntry initialRegisters).isSome = true := by decide +kernel

set_option maxRecDepth 24000 in
private theorem body_public : (publicPath body runningRegisters).isSome = true := by decide +kernel

private theorem observations_append (a b : List Op) (s : CPU) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih => simp only [observations, List.cons_append, ih, execute, List.foldl_cons]

private theorem preserves_public {s t : CPU} (shared : PublicFlow initialRegisters s t) :
    PublicFlow runningRegisters (execute stagedEntry s) (execute stagedEntry t) := by
  have sa := entry_effect s
  have tb := entry_effect t
  have initial (r : Reg) (p : r ∈ initialRegisters) : s.reg r = t.reg r := shared.regs r p
  refine ⟨?_, ?_⟩
  · rw [sa.pc, tb.pc, shared.pc]
  · intro r held
    simp only [runningRegisters, List.mem_cons, List.not_mem_nil, or_false] at held
    rcases held with rfl | rfl | rfl | rfl | rfl
    · exact sa.link.trans ((initial 1 (by decide)).trans tb.link.symm)
    · have sameSP : s.reg (2 : Reg) = t.reg (2 : Reg) := initial 2 (by decide)
      simp only [sa.stack, tb.stack, savedStack, sameSP]
    · exact sa.output.trans ((initial 12 (by decide)).trans tb.output.symm)
    · exact sa.right.trans ((initial 11 (by decide)).trans tb.right.symm)
    · rw [sa.table, tb.table, shared.pc]

theorem public_trace {s t : CPU} (shared : PublicFlow initialRegisters s t) :
    observations stagedCode s = observations stagedCode t := by
  obtain ⟨entryRegisters, checkedEntry⟩ := Option.isSome_iff_exists.mp entry_public
  obtain ⟨exitRegisters, checkedBody⟩ := Option.isSome_iff_exists.mp body_public
  have first := (public_path checkedEntry shared).1
  have second := (public_path checkedBody (preserves_public shared)).1
  rw [shape, observations_append, observations_append, first, second]

end Crypto.BlsFpMul.RISCV64.StandardCall
