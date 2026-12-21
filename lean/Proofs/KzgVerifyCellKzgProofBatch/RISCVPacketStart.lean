import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketEnd
import Proofs.KzgVerifyCellKzgProofBatch.PacketWrites
import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketTransfer

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot)
open Crypto.Kzg.G1Lincomb.RISCV64 (Events)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.Kzg.VerifyImpl.RISCV64 (cycleEvents)

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {a : Values}

structure Bank (l : Layout) (base : Address) (s : CPU) : Prop where
  sp : s.reg 2 = base
  key : s.reg 9 = l.settings
  work : s.reg 22 = l.work + 8#64
  out : s.reg 23 = l.result

theorem Bank.keep {p : Address} (b : Bank l p s) (k : Arrays.Keep s t) : Bank l p t :=
  ⟨k.1.trans b.sp,k.2.1.trans b.key,k.2.2.2.2.2.2.1.trans b.work,
    k.2.2.2.2.2.2.2.1.trans b.out⟩

variable {p : Address}

structure Start (c : Context) (l : Layout) (p : Address) (s : CPU) : Prop where
  pc : s.pc = c.base + 1134#64
  image : Installed c s
  bank : Bank l p s
  store : Grants c .count s
  args : Grants c .first (count s)

theorem Start.counted (h : Start c l p s) (v : Input) :
    Bank l p (count s) ∧ (count s).pc = c.base + 1152#64 ∧
    (count s).reg 26 = Assembly.pairs (l.scratch v) ∧
    (count s).mem = Assembly.counted (l.scratch v) s.mem := by
  obtain ⟨keep,pc,b,m⟩ := count_effect s
  rw [h.bank.work,Assembly.pairs_base l v] at b m
  refine ⟨h.bank.keep keep,?_,b,?_⟩
  · rw [pc,h.pc,BitVec.add_assoc];rfl
  · exact m

def startLog (s : CPU) : Events :=
  observations (code .count) s ++ observations (code .first) (count s)

def initial (s : CPU) := firstArgs (count s)

theorem Start.run (h : Start c l p s) (v : Input) :
    Path c s (startLog s) (initial s) := by
  obtain ⟨bank,pc,_,_⟩ := h.counted v
  have first := replay (c := c) .count s h.pc h.image h.store
  have image := Blocks.keep first h.image
  exact first.append (replay (c := c) .first (count s) pc image
    h.args)

theorem Start.paired (h : Start c l p s) (g : Start c l p t) (v : Input) :
    startLog s = startLog t ∧ (startLog s).length = 11 := by
  have pc := h.pc.trans g.pc.symm
  have work := h.bank.work.trans g.bank.work.symm
  obtain ⟨a,b,_,_⟩ := h.counted v
  obtain ⟨d,e,_,_⟩ := g.counted v
  refine ⟨?_,rfl⟩
  rw [startLog,startLog,count_trace s t pc work,
    firstArgs_trace _ _ (b.trans e.symm)]

#print axioms Bank.keep
#print axioms Start.counted
#print axioms Start.run
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
