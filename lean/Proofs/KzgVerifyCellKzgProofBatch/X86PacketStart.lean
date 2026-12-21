import Proofs.KzgVerifyCellKzgProofBatch.X86PacketEnd
import Proofs.KzgVerifyCellKzgProofBatch.PacketWrites
import Proofs.KzgVerifyCellKzgProofBatch.X86PacketTransfer
import Proofs.KzgVerifyCellKzgProofBatch.X86PacketSIMD

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.X86_64 (Events)
open X86 Crypto.X86_64

variable {c : Context} {l : Layout} {v : Input} {s t u w : Cpu} {a : Values}

structure Bank (l : Layout) (base : Address) (s : Cpu) : Prop where
  sp : s.regs.get .rsp = base
  key : s.regs.get .rbx = l.settings
  work : s.regs.get .r15 = l.work + 8#64
  live : s.ms = none

theorem Bank.keep {p : Address} (b : Bank l p s) (k : Arrays.Keep s t) : Bank l p t :=
  ⟨k.1.trans b.sp,k.2.1.trans b.key,k.2.2.2.2.2.2.1.trans b.work,
    k.2.2.2.2.2.2.2.trans b.live⟩

variable {p : Address}

structure Start (c : Context) (l : Layout) (p : Address) (s : Cpu) : Prop where
  pc : s.rip = c.base + 1828#64
  image : Installed c s
  bank : Bank l p s
  store : Grants c .count s
  args : Grants c .first (count s)

theorem Start.counted (h : Start c l p s) (v : Input) :
    Bank l p (count s) ∧ (count s).rip = c.base + 1843#64 ∧
    (count s).regs.get .r12 = Assembly.pairs (l.scratch v) ∧
    (byteView (count s).mem) = Assembly.counted (l.scratch v) (byteView s.mem) := by
  obtain ⟨stack,key,work,live,pc,b,m⟩ := count_effect s h.bank.live
  rw [h.bank.work,Assembly.pairs_base l v] at b m
  refine ⟨⟨stack.trans h.bank.sp,key.trans h.bank.key,work.trans h.bank.work,live⟩,?_,b,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · rw [m,byteView_write64];rfl

def startLog (s : Cpu) : Events :=
  Native.eventsFor (code .count) s ++ Native.eventsFor (code .first) (count s)

def initial (s : Cpu) := firstArgs (count s)

theorem Start.run (h : Start c l p s) (v : Input) :
    Path c s (startLog s) (initial s) := by
  obtain ⟨bank,pc,_,_⟩ := h.counted v
  have first := replay (c := c) .count s h.pc h.image h.store
  have image := first.keeps_code c.text h.image
  exact first.append (replay (c := c) .first (count s) pc image
    h.args)

theorem Start.paired (h : Start c l p s) (g : Start c l p t) (v : Input) :
    startLog s = startLog t ∧ (startLog s).length = 5 := by
  have pc := h.pc.trans g.pc.symm
  have work := h.bank.work.trans g.bank.work.symm
  obtain ⟨a,b,_,_⟩ := h.counted v
  obtain ⟨d,e,_,_⟩ := g.counted v
  refine ⟨?_,rfl⟩
  rw [startLog,startLog,count_trace s t h.bank.live g.bank.live pc work,
    firstArgs_trace _ _ a.live d.live (b.trans e.symm)]

#print axioms Bank.keep
#print axioms Start.counted
#print axioms Start.run
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
