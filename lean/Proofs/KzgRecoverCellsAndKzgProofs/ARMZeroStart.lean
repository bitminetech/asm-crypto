import Proofs.KzgRecoverCellsAndKzgProofs.ARMZeroSetup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Blocks (Context Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Transform (Keep Log Parsed Rooted)

variable {site : Site} {c : Context} {l : Layout} {v : Input} {s t u w z : State}
  {ys : List CosetEvals} {xs log : Log} {q : Address}

attribute [local irreducible] setup

structure Start (site : Site) (c : Context) (q : Address) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 site.start
  image : Installed c s
  dst : s.readReg64 .x22 + site.delta = q
  live : s.status = .Running
  writable : supply c 16384 (setup site s)

def initial (site : Site) (s : State) := decodedEvents (code site) s

theorem Start.path (h : Start site c q s) :
    Blocks.Path c s (initial site s) (setup site s) := by
  have live := (setup_effect site s).1.2.2.2.2.2.2.2.2.2.trans h.live
  unfold setup at live ⊢
  exact setupReplay site s h.pc h.image live

theorem Start.cursor (h : Start site c q s) : Cursor site c q 16384 (setup site s) := by
  obtain ⟨keep,_,dst,count,_,pc⟩ := setup_effect site s
  refine ⟨?_,Blocks.keep h.path h.image,keep.2.2.2.2.2.2.2.2.2.trans h.live,
    dst.trans h.dst,?_,by decide⟩
  · rw [pc,h.pc,BitVec.add_assoc]
    cases site <;> rfl
  · rw [count]; rfl

theorem Start.trace (h : Start site c q s) (g : Start site c q t) (sp : s.sp = t.sp) :
    initial site s = initial site t :=
  setup_trace site s t (h.pc.trans g.pc.symm) sp

#print axioms Start.path
#print axioms Start.cursor
#print axioms Start.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Clear
