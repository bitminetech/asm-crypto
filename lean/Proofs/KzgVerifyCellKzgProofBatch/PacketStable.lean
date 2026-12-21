import Proofs.KzgVerifyCellKzgProofBatch.PacketWrites

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3400000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Assembly

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.G1Fft (HasPoint same_point)
open Crypto.Kzg.TrustedSetupOfBytes (Points Settings success_decoded)
open EthLib.Cryptography.Kzg (TrustedSetup)
open EthLib.Cryptography.Bls (G1)
open Crypto.BlsFp12Conjugate (copyWords copied_outside)
open Crypto.BlsPairingCheck (read_stored outside_store)
open Crypto.Kzg.VerifyImpl (Holds)
open Crypto.BlsG1Double (readPoint pointValue point_value)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (held read_setup neg_coordinates)
variable {l : Layout} {v : Input} {a : Values} {m t : Arm64.Memory} {i : Nat}
  {r : Region} {n cap x len : Nat}

open Crypto.Kzg.VerifyBlobKzgProofBatch.Differences (Leading)
open Crypto.BlsMillerLoop (Stack)
variable {k : Stack}

theorem steady (room : Table.Room l v k) (frame : Layout.StackOnly k m t) :
    Leading (l.scratch v) 269864 m t :=
  Leading.all (room.space.valid.workspace room.ready.space)
    (by have := (room.space.valid.workspace room.ready.space).space;omega)
    (fun q hit => frame q (fun bad => room.space.scratch q ⟨bad,hit⟩))

theorem Powered.move (h : Powered v (l.scratch v) m a)
    (room : Table.Room l v k) (frame : Layout.StackOnly k m t) :
    Powered v (l.scratch v) t a := by
  have ready := room.space.valid.workspace room.ready.space
  exact h.leading ready (steady room frame) (by decide) (by have := ready.space;omega)

theorem Flipped.move (h : Flipped v (l.scratch v) m a)
    (room : Table.Room l v k) (frame : Layout.StackOnly k m t) :
    Flipped v (l.scratch v) t a := by
  have ready := room.space.valid.workspace room.ready.space
  exact ⟨h.toPowered.move room frame,(steady room frame).point ready (y := 269576)
    (by decide) (by decide) (by have := ready.space;omega) h.flipped⟩

theorem Subtracted.move (h : Subtracted v (l.scratch v) m a)
    (room : Table.Room l v k) (frame : Layout.StackOnly k m t) :
    Subtracted v (l.scratch v) t a := by
  have ready := room.space.valid.workspace room.ready.space
  exact ⟨h.toPowered.move room frame,(steady room frame).point ready (y := 269720)
    (by decide) le_rfl (by have := ready.space;omega) h.difference⟩

theorem Added.move (h : Added v (l.scratch v) m a)
    (room : Table.Room l v k) (frame : Layout.StackOnly k m t) :
    Added v (l.scratch v) t a := by
  have ready := room.space.valid.workspace room.ready.space
  exact ⟨h.toPowered.move room frame,(steady room frame).holds ready (y := 269432)
    (by decide) (by decide) (by have := ready.space;omega) h.second⟩

theorem settings_move (h : Settings l.settings m v.setup) (room : Table.Room l v k)
    (frame : ∀ q, ¬k.full.Contains q → ¬(l.scratch v).Contains q → t.cells q = m.cells q) :
    Settings l.settings t v.setup := by
  apply h.keep room.space.valid.settings
  intro q hit
  exact frame q (fun bad => room.space.inputs .settings q ⟨bad,hit⟩)
    (fun bad => (room.space.valid.stable .settings).1 q ⟨hit,bad⟩)

#print axioms steady
#print axioms Powered.move
#print axioms Flipped.move
#print axioms Subtracted.move
#print axioms Added.move
#print axioms settings_move
end Crypto.Kzg.VerifyCellKzgProofBatch.Assembly
