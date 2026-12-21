import Proofs.KzgVerifyCellKzgProofBatch.X86PacketNeg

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

open Crypto.Kzg.G1Fft.X86_64.Session
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (Leading)
variable {z : Cpu} {b : Child} {xs : Events}
attribute [local irreducible] entered

theorem Here.stackOnly (h : Here c b l v (stack z).body s) (room : Table.Room l v (stack z)) :
    Layout.StackOnly (stack z) (byteView s.mem) (byteView (entered c b s).mem) := by
  rw [h.memory]
  intro q free
  exact Crypto.BlsPairingCheck.outside_store _ _ (Stack.link_valid room.space.room) q
    (fun hit => free (Stack.link_in room.space.room q hit))

variable (h : Negate c l v (stack z).body s) (room : Table.Room l v (stack z))
include h

theorem Negate.stackOnly (space : Table.Room l v (stack z)) :
    Layout.StackOnly (stack z) (byteView s.mem) (byteView h.child.cpu.mem) := by
  rw [h.cpu]
  exact h.here.stackOnly space

include room

theorem Negate.frame :
    Within (Crypto.BlsG1Neg.X86Profiles.frameRegion h.child.cpu) (stack z).full := by
  have ptr : h.child.cpu.regs.get .rsp = (stack z).child := h.active.bank.sp
  unfold Crypto.BlsG1Neg.X86Profiles.frameRegion
  rw [ptr]
  exact Stack.child_in (len := 64) room.space.room (by change 64 ≤ 3688;decide)

theorem Negate.kept (r : Neg.Serial h.child xs u) (q : Address)
    (free : ¬(stack z).full.Contains q) (away : ¬(slot (l.scratch v) 269576 144).Contains q) :
    (byteView u.mem).cells q = (byteView s.mem).cells q :=
  (h.outside r q (fun hit => free (h.frame room q hit)) away).trans (h.stackOnly room q free)

theorem Negate.flipped (r : Neg.Serial h.child xs u)
    (initial : Assembly.Powered v (l.scratch v) (byteView s.mem) a) :
    Assembly.Flipped v (l.scratch v) (byteView u.mem) a := by
  have ready := room.space.valid.workspace room.ready.space
  have bounds := ready.space
  have before : Assembly.Powered v (l.scratch v) (byteView h.child.cpu.mem) a :=
    initial.leading (x := 269432) ready (Leading.all ready (by omega)
      (fun q hit => h.stackOnly room q (fun bad => room.space.scratch q ⟨bad,hit⟩))) le_rfl (by omega)
  exact before.flip ready (h.value r)
    (fun q hit => h.outside r q (fun bad => room.space.scratch q ⟨h.frame room q bad,hit⟩))

#print axioms Here.stackOnly
#print axioms Negate.stackOnly
#print axioms Negate.frame
#print axioms Negate.kept
#print axioms Negate.flipped
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Packing
