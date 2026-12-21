import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketEnd
import Proofs.KzgVerifyCellKzgProofBatch.PacketWrites
import Proofs.KzgVerifyCellKzgProofBatch.ARMPacketTransfer

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.ARM64 (Events)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {a : Values}

structure Bank (l : Layout) (base : Address) (s : State) : Prop where
  sp : s.sp = base
  key : s.readReg64 .x19 = l.settings
  work : s.readReg64 .x24 = l.work + 8#64
  out : s.readReg64 .x25 = l.result
  live : s.status = .Running

theorem Bank.keep {p : Address} (b : Bank l p s) (k : Arrays.Keep s t) : Bank l p t :=
  ⟨k.1.trans b.sp,k.2.1.trans b.key,k.2.2.2.2.2.2.1.trans b.work,
    k.2.2.2.2.2.2.2.1.trans b.out,
    k.2.2.2.2.2.2.2.2.2.trans b.live⟩

variable {p : Address}

structure Start (c : Context) (l : Layout) (p : Address) (s : State) : Prop where
  pc : s.pc = c.base + 1480#64
  image : Installed c s
  bank : Bank l p s
  write : s.mem.canWrite (s.readReg64 .x24 + 268992#64) 8 = true

theorem Start.counted (h : Start c l p s) (v : Input) :
    Bank l p (count s) ∧ (count s).pc = c.base + 1496#64 ∧
    (count s).readReg64 .x28 = Assembly.pairs (l.scratch v) ∧
    (count s).mem = Assembly.counted (l.scratch v) s.mem := by
  obtain ⟨keep,pc,b,m⟩ := count_effect s h.write
  rw [h.bank.work,Assembly.pairs_base l v] at b m
  refine ⟨h.bank.keep keep,?_,b,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · exact m

def startLog (s : State) : Events :=
  decodedEvents (code .count) s ++ decodedEvents (code .first) (count s)

def initial (s : State) := firstArgs (count s)

theorem Start.run (h : Start c l p s) (v : Input) :
    Path c s (startLog s) (initial s) := by
  obtain ⟨bank,pc,_,_⟩ := h.counted v
  have first := replay (c := c) .count s h.pc h.image bank.live
  have image := Blocks.keep first h.image
  exact first.append (replay (c := c) .first (count s) pc image
    (bank.keep (firstArgs_effect _).1).live)

theorem Start.paired (h : Start c l p s) (g : Start c l p t) (v : Input) :
    startLog s = startLog t ∧ (startLog s).length = 8 := by
  have pc := h.pc.trans g.pc.symm
  have work := h.bank.work.trans g.bank.work.symm
  obtain ⟨a,b,_,_⟩ := h.counted v
  obtain ⟨d,e,_,_⟩ := g.counted v
  refine ⟨?_,rfl⟩
  rw [startLog,startLog,count_trace s t pc (h.bank.sp.trans g.bank.sp.symm) h.write g.write work,
    firstArgs_trace _ _ (b.trans e.symm) (a.sp.trans d.sp.symm)]

#print axioms Bank.keep
#print axioms Start.counted
#print axioms Start.run
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Packing
