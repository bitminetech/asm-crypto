import Proofs.BlsMillerAdd.RISCVCopy
import Proofs.BlsMillerAdd.RISCVSum

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMiller (Layout)
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.BlsG2Add.RISCV64 (aesOps loop_keeps_reg execute_keeps_reg)
open Crypto.HMACSHA256.RISCV64 (frameSlot)

def safe (ops : List Op) (r : Reg) : Bool :=
  (aesOps ops).all fun op => op.registerTarget != some r

def guarded (r : Reg) : Bool :=
  safe copyQ r && safe copyCycle r && safe oneSetup r && safe oneCycle r && safe copyT r

def stagedState (s : CPU) := afterT (afterOne (afterQ s))

theorem stage_registers (s : CPU) (r : Reg) (check : guarded r = true) :
    (afterQ s).reg r = s.reg r ∧ (afterOne (afterQ s)).reg r = s.reg r ∧
    (stagedState s).reg r = s.reg r := by
  simp only [guarded, Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨q,c⟩,a⟩,b⟩,t⟩ := check
  have qreg : (afterQ s).reg r = s.reg r :=
    (loop_keeps_reg (execute copyQ s) copyCycle r c 24).trans (execute_keeps_reg s copyQ r q)
  have zreg : (afterOne (afterQ s)).reg r = s.reg r :=
    (loop_keeps_reg (execute oneSetup (afterQ s)) oneCycle r b 6).trans ((execute_keeps_reg _ oneSetup r a).trans qreg)
  exact ⟨qreg, zreg,
    (loop_keeps_reg (execute copyT (afterOne (afterQ s))) copyCycle r c 36).trans ((execute_keeps_reg _ copyT r t).trans zreg)⟩

theorem stage_preserved (s : CPU) (i : Fin 13) :
    (stagedState s).reg (frameSlot i.val).register = s.reg (frameSlot i.val).register := by
  have h : ∀ j : Fin 13, guarded (frameSlot j.val).register = true := by
    intro j
    fin_cases j <;> decide
  exact (stage_registers s _ (h i)).2.2

theorem keep_pointers {l : Layout} {s t : CPU} (p : Pointers l s)
    (same : ∀ r, guarded r = true → t.reg r = s.reg r) : Pointers l t :=
  ⟨(same 18 (by decide)).trans p.point, (same 19 (by decide)).trans p.affine,
   (same 20 (by decide)).trans p.scalar, (same 9 (by decide)).trans p.line,
   (same 21 (by decide)).trans p.work, (same 2 (by decide)).trans p.sp⟩

#print axioms stage_registers
#print axioms stage_preserved
#print axioms keep_pointers

end Crypto.BlsMillerAdd.RISCV64
