import Proofs.AES128GHASH.RISCV64.Block
import Proofs.AES128GHASH.RISCV64.Frame
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

private theorem explicit_init :
    initMultiply =
      [scalar (.addi 12 12 16) 2, scalar (.addi 13 13 (-16#64)) 2,
       scalar (.addi 6 0 0) 2, scalar (.addi 7 0 0) 2,
       scalar (.add 28 0 16) 2, scalar (.add 29 0 17) 2, scalar (.addi 8 0 128) 4] := rfl

private theorem step_addi (s : CPU) (dst src : Reg) (imm : Crypto.RISCV64.Addr) (width : Nat) :
    (scalar (.addi dst src imm) width).step s = (s.advance width).put dst (s.reg src + imm) := rfl

private theorem step_add (s : CPU) (dst x y : Reg) (width : Nat) :
    (scalar (.add dst x y) width).step s = (s.advance width).put dst (s.reg x + s.reg y) := rfl

private def beforeSetup : List Op := ((firstLoad ++ mixWord 14) ++ secondLoad) ++ mixWord 15

def headerRegs : List Reg := [1, 2, 3, 4, 9, 10, 11, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27]

private theorem assembly_keeps (ops : List Op) (s : CPU) (r : Reg)
    (keeps : ops.all (fun op => decide (op.registerTarget ≠ some r)) = true) :
    (runDecoded ops s).reg r = s.reg r := by
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op found
  exact of_decide_eq_true (List.all_eq_true.mp keeps op found)

private theorem setupHeader (s : CPU) (r : Reg) (header : r ∈ headerRegs) :
    (runDecoded prepareBlock s).reg r = s.reg r := by
  apply assembly_keeps
  have all : headerRegs.all (fun r => prepareBlock.all (fun op => decide (op.registerTarget ≠ some r))) = true :=
    by decide +kernel
  exact List.all_eq_true.mp all r header

theorem prepare_cursor (s : CPU) :
    let out := runDecoded prepareBlock s
    out.reg 12#5 = s.reg 12#5 + 16#64 ∧ out.reg 13#5 = s.reg 13#5 - 16#64 := by
  have split : prepareBlock = beforeSetup ++ initMultiply := rfl
  have run : runDecoded (beforeSetup ++ initMultiply) s =
      runDecoded initMultiply (runDecoded beforeSetup s) := by simp [runDecoded, List.foldl_append]
  let mid := runDecoded beforeSetup s
  have src : mid.reg 12#5 = s.reg 12#5 := assembly_keeps beforeSetup s 12#5 (by decide +kernel)
  have len : mid.reg 13#5 = s.reg 13#5 := assembly_keeps beforeSetup s 13#5 (by decide +kernel)
  have step (m : CPU) :
      let out := runDecoded initMultiply m
      out.reg 12#5 = m.reg 12#5 + 16#64 ∧ out.reg 13#5 = m.reg 13#5 - 16#64 := by
    simp only [explicit_init, runDecoded, List.foldl_cons, List.foldl_nil, step_addi, step_add]
    simp (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      Crypto.RISCV64.reg_zero, if_false, if_true, BitVec.sub_eq_add_neg]
    all_goals exact ⟨rfl, rfl⟩
  have changed := step mid
  rw [src, len] at changed
  simp only [split, run]
  exact changed

theorem block_preserves (s : CPU) (r : Reg) (header : r ∈ headerRegs) :
    (runBlock s).reg r = s.reg r := by
  let prepared := runDecoded prepareBlock s
  let doneState := runMultiply prepared 128
  have listed : r ∈ loopSaved := by
    have inclusion : headerRegs.all (fun r => decide (r ∈ loopSaved)) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp inclusion r header)
  have saves : saveProduct.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
    have all : headerRegs.all (fun r => saveProduct.all
        (fun op => decide (op.registerTarget ≠ some r))) = true := by decide +kernel
    exact List.all_eq_true.mp all r header
  exact (assembly_keeps saveProduct doneState r saves).trans
    ((multiply_keeps prepared r listed 128).trans (setupHeader s r header))

theorem block_cursor (s : CPU) :
    (runBlock s).reg 12#5 = s.reg 12#5 + 16#64 ∧ (runBlock s).reg 13#5 = s.reg 13#5 - 16#64 := by
  let prepared := runDecoded prepareBlock s
  let doneState := runMultiply prepared 128
  have hp := prepare_cursor s
  have src := assembly_keeps saveProduct doneState 12#5 (by decide +kernel)
  have len := assembly_keeps saveProduct doneState 13#5 (by decide +kernel)
  exact ⟨src.trans ((multiply_keeps prepared 12#5 (by decide +kernel) 128).trans hp.1),
    len.trans ((multiply_keeps prepared 13#5 (by decide +kernel) 128).trans hp.2)⟩

#print axioms block_cursor
end AES128GHASH.RV64
