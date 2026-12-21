import Proofs.KzgRecoverCellsAndKzgProofs.RISCVZeroSetup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Blocks (Context Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Transform (Keep Log Parsed Rooted)

variable {site : Site} {c : Context} {l : Layout} {v : Input} {s t u w z : CPU}
  {ys : List CosetEvals} {xs log : Log} {q : Address}

attribute [local irreducible] setup

structure Start (site : Site) (c : Context) (q : Address) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 site.start
  image : Installed c s
  dst : s.reg 20 + site.delta = q
  rights : SetupGrants c site s
  writable : supply c 32768 (setup site s)

def initial (site : Site) (s : CPU) := observations (code site) s

theorem Start.path (h : Start site c q s) :
    Blocks.Path c s (initial site s) (setup site s) := by
  unfold setup
  exact setupReplay site s h.pc h.image h.rights

theorem Start.cursor (h : Start site c q s) : Cursor site c q 32768 (setup site s) := by
  obtain ⟨_,_,dst,count,_,pc⟩ := setup_effect site s
  refine ⟨?_,Blocks.keep h.path h.image,
    dst.trans h.dst,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc]
    cases site <;> rfl
  · rw [count]; rfl

theorem Start.trace (h : Start site c q s) (g : Start site c q t) :
    initial site s = initial site t :=
  setup_trace site s t (h.pc.trans g.pc.symm)

#print axioms Start.path
#print axioms Start.cursor
#print axioms Start.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Clear
