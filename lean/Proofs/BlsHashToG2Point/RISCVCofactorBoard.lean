import Proofs.BlsHashToG2Point.RISCVSeed
import Proofs.BlsHashToG2Point.RISCVSupply

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2Point.RISCV64.Stages

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsClearCofactor.RISCV64 (scopeAt Included)
open Crypto.Baseline (BorrowScope)

structure CofactorSpace (l : Layout) (base top : Addr) (sc : BorrowScope) : Prop where
  ram : ∀ p, sc.protected p → RAMWindow p 1
  bounds : ∀ s : CPU, s.pc = base + BitVec.ofInt 64 CallSite.clear.delta → s.reg 2 = top →
    Phase.Operands l (s.reg 10) (s.reg 11) (s.reg 12) .clear → Included (scopeAt s) sc

variable {l : Layout} {base top : Addr} {sc : BorrowScope} {a s : CPU} {i : Phase} {active : 0 < i.remaining}

theorem CofactorSpace.board (g : CofactorSpace l base top sc) (h : AtEntry l base top a i active s)
    (last : i = .clear) (u : ClearCall.Setup l (base + BitVec.ofInt 64 (site i active).delta) s) :
    Nonempty (ClearCall.invoke u).Environment := by
  subst i
  have sub := g.bounds s h.pc h.stack h.operands
  obtain ⟨m,board,matchCPU⟩ := seed s
  exact ⟨{
    initial := m
    board := board
    state := matchCPU
    schedule := ⟨fun _ t => t.mem,fun _ _ _ _ => rfl⟩
    event := fun _ _ => ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩
    permitted := fun _ _ => ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩
    ram := fun p hold => g.ram p (sub.protectedAt p hold)
  }⟩

#print axioms CofactorSpace.board

end Crypto.BlsHashToG2Point.RISCV64.Stages
