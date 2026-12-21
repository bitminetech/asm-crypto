import Proofs.KzgVerifyCellKzgProofBatch.X86PacketTwist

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

open Crypto.BlsMillerLoop (Stack Within)

variable {z : Cpu} {xs : Events}
variable (h : Twist c l v (stack z).body s) (room : Table.Room l v (stack z))
attribute [local irreducible] entered
include h room

theorem Twist.frame :
    Within (Crypto.BlsG2Neg.X86_64.frameRegion h.child.cpu) (stack z).full := by
  have ptr : h.child.cpu.regs.get .rsp = (stack z).child :=
    h.active.bank.sp
  unfold Crypto.BlsG2Neg.X86_64.frameRegion Crypto.BlsG2Neg.X86_64.stack
  rw [ptr]
  exact Stack.child_in (len := 128) room.space.room (by change 128 ≤ 3688;decide)

theorem Twist.kept (r : Twisted h xs u) (q : Address)
    (free : ¬(stack z).full.Contains q) (away : ¬(slot (l.scratch v) 269576 288).Contains q) :
    (byteView u.mem).cells q = (byteView h.child.cpu.mem).cells q := by
  apply r.frame.outside q _ (fun hit => free (h.frame room q hit))
  change ¬(⟨h.child.cpu.regs.get .rsi,288⟩ : Region).Contains q
  rw [h.args.2,Assembly.addr _ 584 288]
  exact away

theorem Twist.packet (r : Twisted h xs u)
    (before : Assembly.Added v (l.scratch v) (byteView s.mem) a)
    (setup : TrustedSetupOfBytes.Settings l.settings (byteView s.mem) v.setup) :
    Packet (Assembly.pairs (l.scratch v)) (byteView u.mem) v a := by
  have frame : Layout.StackOnly (stack z) (byteView s.mem) (byteView h.child.cpu.mem) := by
    rw [h.cpu]
    exact h.here.stackOnly room
  have ready := room.space.valid.workspace room.ready.space
  have settings := Assembly.settings_move setup room (t := (byteView h.child.cpu.mem)) (fun q free _ => frame q free)
  exact (before.move room frame).finish ready (Assembly.negative settings (h.value r))
    (fun q hit => h.kept room r q (fun bad => room.space.scratch q ⟨bad,hit⟩))

#print axioms Twist.frame
#print axioms Twist.kept
#print axioms Twist.packet
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
