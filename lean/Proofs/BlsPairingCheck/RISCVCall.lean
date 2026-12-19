import Proofs.BlsPairingCheck.RISCVPorts
import Proofs.BlsPairingCheck.RISCVCode
import Proofs.BlsMillerLoop.RISCVCarry

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch)
open Crypto.BlsMillerLoop.RISCV64 (entered call_sp)

variable {s t start : Crypto.RISCV64.CPU} {l : Layout} {i k : Nat} (base : Word) (site : Nat) (delta : Int)

theorem transfer (s : Crypto.RISCV64.CPU) (pc : s.pc = base + BitVec.ofNat 64 site) :
    (call delta site).step s =
      entered base site delta s :=
  BlsMillerLoop.RISCV64.call_effect _ _ _ _ pc

theorem dispatch (same : t.mem = s.mem)
    (st : Stack) : Dispatch st (memory s) (memory (entered base site delta t)) := by
  intro p _
  change t.mem.cells p = s.mem.cells p
  rw [same]

theorem G1Args.called (h : G1Args l i k s) :
    G1Args l i k (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.input
    · exact h.output

theorem G2Args.called (h : G2Args l i k s) :
    G2Args l i k (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.input
    · exact h.output

theorem MillerArgs.called (h : MillerArgs l k s) :
    MillerArgs l k (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.output
    · exact h.input
    · exact h.count
    · exact h.pool

theorem ConjArgs.called (h : ConjArgs l s) :
    ConjArgs l (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.input
    · exact h.output

theorem MulArgs.called (h : MulArgs l s) :
    MulArgs l (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.left
    · exact h.right
    · exact h.output

theorem FinalArgs.called (h : FinalArgs l s) :
    FinalArgs l (entered base site delta s) :=
  by
    constructor <;> simp [entered,CPU.reg,CPU.put]
    · exact h.input
    · exact h.work
    · exact h.output

#print axioms transfer
#print axioms dispatch
#print axioms G1Args.called
#print axioms G2Args.called
#print axioms MillerArgs.called
#print axioms ConjArgs.called
#print axioms MulArgs.called
#print axioms FinalArgs.called

end Crypto.BlsPairingCheck.RISCV64
