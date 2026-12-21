import Proofs.KzgVerifyCellKzgProofBatch.PacketTail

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

def counted (r : Region) (m : Arm64.Memory) := m.write64 (pairs r) 2#64
def copied (r : Region) (m : Arm64.Memory) :=
  copyWords (counted r m) (pairs r + 8#64) (slot r 268416 144).base 18
def prepared (l : Layout) (v : Input) (m : Arm64.Memory) :=
  copyWords (copied (l.scratch v) m) (pairs (l.scratch v) + 152#64) (l.settings + 1198080#64) 36

theorem pairs_base (l : Layout) (v : Input) :
    l.work + 8#64 + 268992#64 = pairs (l.scratch v) := by
  rw [BitVec.add_assoc]; rfl

theorem proof_base (l : Layout) (v : Input) :
    l.work + 8#64 + 268416#64 = (slot (l.scratch v) 268416 144).base := by
  rw [BitVec.add_assoc]; rfl

theorem copied_frame (ready : BatchImages.Workspace.Ready r cap n)
    (q : Address) (away : ¬r.Contains q) :
    (copied r m).cells q = m.cells q := by
  have room := ready.space
  have one := ready.usable 268992 8 (by decide) (by omega)
  have two := ready.usable 269000 144 (by decide) (by omega)
  rw [copied,addr r 8 144]
  exact Eq.trans (copied_outside (counted r m) (slot r (268992+8) 144).base (slot r 268416 144).base 18 two.valid q (fun hit => away (two.inside q hit)))
    (outside_store (a := pairs r) m 2#64 one.valid q (fun hit => away (one.inside q hit)))

theorem prepared_frame (ready : BatchImages.Workspace.Ready (l.scratch v) cap n)
    (q : Address) (away : ¬(l.scratch v).Contains q) :
    (prepared l v m).cells q = m.cells q := by
  have room := ready.space
  have three := ready.usable 269144 288 (by decide) (by omega)
  rw [prepared,addr _ 152 288]
  exact Eq.trans (copied_outside (copied (l.scratch v) m) (slot (l.scratch v) (268992+152) 288).base
      (l.settings + 1198080#64) 36 three.valid q (fun hit => away (three.inside q hit)))
    (copied_frame (m := m) ready q away)

theorem Terms.prepare (h : Terms v (l.scratch v) m a) (valid : l.Valid v)
    (ready : BatchImages.Workspace.Ready (l.scratch v) cap n)
    (settings : Settings l.settings m v.setup) :
    Powered v (l.scratch v) (prepared l v m) a ∧
    Settings l.settings (prepared l v m) v.setup := by
  have sep (q : Address) (hit : l.setup.Contains q) : ¬(l.scratch v).Contains q :=
    fun bad => (valid.stable .settings).1 q ⟨hit,bad⟩
  have first : Copied v (l.scratch v) (copied (l.scratch v) m) a :=
    (h.store ready).copy ready rfl
  have kept : Settings l.settings (copied (l.scratch v) m) v.setup :=
    settings.keep valid.settings (fun q hit => copied_frame ready q (sep q hit))
  exact ⟨first.copy ready kept rfl,settings.keep valid.settings
    (fun q hit => prepared_frame ready q (sep q hit))⟩

#print axioms pairs_base
#print axioms proof_base
#print axioms copied_frame
#print axioms prepared_frame
#print axioms Terms.prepare
end Crypto.Kzg.VerifyCellKzgProofBatch.Assembly
