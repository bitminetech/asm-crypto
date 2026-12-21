import Proofs.KzgRecoverCellsAndKzgProofs.X86ZeroSetup

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Blocks (Context Installed)
open Crypto.BlsMillerLoop (Stack Unchanged)
open EthLib.Cryptography.Kzg (CosetEvals)
open Arena (area Impact)
open Transform (Keep Log Parsed Rooted)
open Crypto.X86_64 (byteView DataByte)

variable {site : Site} {c : Context} {l : Layout} {v : Input} {s t u w z : Cpu}
  {ys : List CosetEvals} {xs log : Log} {q : Address}

attribute [local irreducible] setup

structure Start (site : Site) (c : Context) (q : Address) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 site.start
  image : Installed c s
  dst : s.regs.get .r13 + site.delta = q
  live : s.ms = none
  df : s.flags.df = false
  rights : SetupGrants c site s
  fetch : ∀ p, DataByte ⟨false,c.base + BitVec.ofNat 64 site.loop,2⟩ p →
    canonical p = true ∧ c.auth.executable p
  write : ∀ i < 262144, canonical (q + BitVec.ofNat 64 i) = true ∧ c.auth.writable (q + BitVec.ofNat 64 i)

def initial (site : Site) (s : Cpu) := Crypto.Kzg.CellChallenge.X86_64.eventsFor (code site) s

theorem Start.path (h : Start site c q s) :
    Blocks.Path c s (initial site s) (setup site s) := by
  unfold setup
  exact setupReplay site s h.pc h.image h.rights

theorem Start.cursor (h : Start site c q s) : Cursor site c q 262144 (setup site s) := by
  obtain ⟨keep,_,pc,dst,count,zero,df⟩ := setup_effect site s h.live
  refine ⟨?_,Blocks.keep h.path h.image,keep.2.2.2.2.2.2.2.trans h.live,df.trans h.df,zero,
    dst.trans h.dst,?_,h.fetch,h.write⟩
  · rw [pc,h.pc,BitVec.add_assoc]
    cases site <;> rfl
  · rw [count]; rfl

theorem Start.trace (h : Start site c q s) (g : Start site c q t) :
    initial site s = initial site t :=
  setup_trace site s t h.live g.live (h.pc.trans g.pc.symm)

#print axioms Start.path
#print axioms Start.cursor
#print axioms Start.trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Entrance.Clear
