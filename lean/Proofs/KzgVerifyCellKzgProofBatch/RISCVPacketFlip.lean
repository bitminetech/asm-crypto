import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketNeg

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

open Crypto.Kzg.G1Fft.RISCV64.Session
open Crypto.BlsMillerLoop (Stack Within)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (Leading)
variable {z : CPU} {b : Child} {xs : Events}
attribute [local irreducible] entered

theorem Here.stackOnly (h : Here c b l v (stack z).body s) :
    Layout.StackOnly (stack z) s.mem (entered c b s).mem := by
  rw [h.memory]
  exact fun _ _ => rfl

variable (h : Negate c l v (stack z).body s) (room : Table.Room l v (stack z))
include h

theorem Negate.stackOnly :
    Layout.StackOnly (stack z) s.mem h.child.cpu.mem := by
  rw [h.cpu]
  exact h.here.stackOnly

include room

theorem Negate.frame :
    Within (Crypto.BlsG1Neg.RISCV64Actual.frameRegion h.child.cpu) (stack z).full := by
  have ptr : h.child.cpu.reg 2#5 = (stack z).child := by
    exact h.active.bank.sp.trans (by simp [Stack.child,stack])
  unfold Crypto.BlsG1Neg.RISCV64Actual.frameRegion Crypto.BlsG1Neg.RISCV64Actual.frameBase
  rw [ptr]
  exact Stack.child_in (len := 112) room.space.room (by change 112 ≤ 3776;decide)

theorem Negate.kept (r : Neg.Serial h.child xs u) (q : Address)
    (free : ¬(stack z).full.Contains q) (away : ¬(slot (l.scratch v) 269576 144).Contains q) :
    u.mem.cells q = s.mem.cells q :=
  (h.outside r q (fun hit => free (h.frame room q hit)) away).trans (h.stackOnly q free)

theorem Negate.flipped (r : Neg.Serial h.child xs u)
    (initial : Assembly.Powered v (l.scratch v) s.mem a) :
    Assembly.Flipped v (l.scratch v) u.mem a := by
  have ready := room.space.valid.workspace room.ready.space
  have bounds := ready.space
  have before : Assembly.Powered v (l.scratch v) h.child.cpu.mem a :=
    initial.leading (x := 269432) ready (Leading.all ready (by omega)
      (fun q hit => h.stackOnly q (fun bad => room.space.scratch q ⟨bad,hit⟩))) le_rfl (by omega)
  exact before.flip ready (h.value r)
    (fun q hit => h.outside r q (fun bad => room.space.scratch q ⟨h.frame room q bad,hit⟩))

#print axioms Here.stackOnly
#print axioms Negate.stackOnly
#print axioms Negate.frame
#print axioms Negate.kept
#print axioms Negate.flipped
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
