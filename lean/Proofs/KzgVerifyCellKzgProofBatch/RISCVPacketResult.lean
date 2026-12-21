import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketSeries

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

variable {z m n : CPU} {xs ys fs gs : Events}

variable (h : Series c l v (stack z).body s xs ys fs gs t u m n)
variable (room : Table.Room l v (stack z))
include h room

theorem Series.beforeTwist (q : Address) (free : ¬(stack z).full.Contains q)
    (away : ¬(l.scratch v).Contains q) : m.mem.cells q = s.mem.cells q := by
  have ready := room.space.valid.workspace room.ready.space
  have space := ready.space
  have neg : ¬(slot (l.scratch v) 269576 144).Contains q :=
    fun bad => away ((ready.usable 269576 144 (by decide) (by omega)).inside q bad)
  have sub : ¬(slot (l.scratch v) 269720 144).Contains q :=
    fun bad => away ((ready.usable 269720 144 (by decide) (by omega)).inside q bad)
  have add : ¬(slot (l.scratch v) 269432 144).Contains q :=
    fun bad => away ((ready.usable 269432 144 (by decide) (by omega)).inside q bad)
  exact (h.sum.kept room q free add).trans ((h.difference.kept room q free sub).trans
    (h.neg.kept room h.flipped q free neg))

theorem Series.outside (q : Address) (free : ¬(stack z).full.Contains q)
    (away : ¬(l.scratch v).Contains q) : n.mem.cells q = s.mem.cells q := by
  have ready := room.space.valid.workspace room.ready.space
  have frame : Layout.StackOnly (stack z) m.mem h.last.child.cpu.mem := by
    rw [h.last.cpu]
    exact h.last.here.stackOnly
  have neg : ¬(slot (l.scratch v) 269576 288).Contains q :=
    fun bad => away ((ready.usable 269576 288 (by decide) (by have := ready.space;omega)).inside q bad)
  exact (h.last.kept room h.written q free neg).trans
    ((frame q free).trans (h.beforeTwist room q free away))

theorem Series.packet (initial : Assembly.Powered v (l.scratch v) s.mem a)
    (setup : TrustedSetupOfBytes.Settings l.settings s.mem v.setup) :
    Packet (Assembly.pairs (l.scratch v)) n.mem v a := by
  have first := h.neg.flipped room h.flipped initial
  have sub := h.difference.subtract room first
  have add := h.sum.add room sub
  exact h.last.packet room h.written add (Assembly.settings_move setup room (h.beforeTwist room))

#print axioms Series.beforeTwist
#print axioms Series.outside
#print axioms Series.packet
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
