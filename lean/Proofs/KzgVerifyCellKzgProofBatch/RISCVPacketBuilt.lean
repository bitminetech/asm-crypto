import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketTwist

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

open Crypto.BlsMillerLoop (Stack Within)

variable {z : CPU} {xs : Events}
variable (h : Twist c l v (stack z).body s) (room : Table.Room l v (stack z))
attribute [local irreducible] entered
include h room

theorem Twist.frame :
    Within (Crypto.BlsG2Neg.RISCV64.frameRegion h.child.cpu) (stack z).full := by
  have ptr : h.child.cpu.reg 2#5 = (stack z).child :=
    h.active.bank.sp.trans (by simp [Stack.child,stack])
  unfold Crypto.BlsG2Neg.RISCV64.frameRegion
  rw [ptr]
  exact Stack.child_in (len := 224) room.space.room (by change 224 ≤ 3776;decide)

theorem Twist.kept (r : Twisted h xs u) (q : Address)
    (free : ¬(stack z).full.Contains q) (away : ¬(slot (l.scratch v) 269576 288).Contains q) :
    u.mem.cells q = h.child.cpu.mem.cells q := by
  apply r.frame.outside q _ (fun hit => free (h.frame room q hit))
  change ¬(⟨h.child.cpu.reg 11,288⟩ : Region).Contains q
  rw [h.args.2,Assembly.addr _ 584 288]
  exact away

theorem Twist.packet (r : Twisted h xs u)
    (before : Assembly.Added v (l.scratch v) s.mem a)
    (setup : TrustedSetupOfBytes.Settings l.settings s.mem v.setup) :
    Packet (Assembly.pairs (l.scratch v)) u.mem v a := by
  have frame : Layout.StackOnly (stack z) s.mem h.child.cpu.mem := by
    rw [h.cpu]
    exact h.here.stackOnly
  have ready := room.space.valid.workspace room.ready.space
  have settings := Assembly.settings_move setup room (t := h.child.cpu.mem) (fun q free _ => frame q free)
  exact (before.move room frame).finish ready (Assembly.negative settings (h.value r))
    (fun q hit => h.kept room r q (fun bad => room.space.scratch q ⟨bad,hit⟩))

#print axioms Twist.frame
#print axioms Twist.kept
#print axioms Twist.packet
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
