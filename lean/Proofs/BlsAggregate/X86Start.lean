import Proofs.BlsAggregate.X86Finish
import Proofs.BlsAggregate.X86SetupTrace

set_option maxRecDepth 24000
set_option maxHeartbeats 4800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule Family)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (byteView DataByte)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature)

variable [FeatureProfile]

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)

structure Resources (o : Cpu) (a : Authority) : Prop extends PublishResources o a where
  final : FinishResources o a
  live : o.ms = none
  empty : canonical (o.rip + 426#64) = true
  ownCode : loaded instructions o.rip o
  grants : DataGrants a capture o
  setupRights : InitRights a o.rip (layoutAt o).low
  pool : literal (byteView o.mem) (oneLiteral o.rip).base

variable {o b s t u : Cpu} {i off : Nat} {p q : G2} {k : BLSSignature} {tail : Signatures}
  {a d : Authority}

theorem Resources.capture (r : Resources o a) :
    Captured o (afterCapture o) ∧ Path hasADX o.rip a o (parentTrace Crypto.BlsAggregate.X86_64.capture o) (afterCapture o) := by
  have cap := capture_effect o (intact o r.placed) r.live r.empty
  exact ⟨cap,.parent (fragment_replay (off := 0) fragments.1 (by exact (BitVec.add_zero o.rip).symm)
    r.ownCode r.auth r.grants cap.live)⟩

theorem Resources.capturedCode (r : Resources o a) (h : Captured o s) : loaded instructions o.rip s := by
  apply r.code
  rw [h.memory]
  exact Preserves.refl _ _

theorem Resources.nil (r : Resources o a) (h : Captured o s) (nil : entries o = []) :
    Path hasADX o.rip a s (parentTrace emptyList s) (execute emptyList s) ∧ Exit o (execute emptyList s) := by
  have target : canonical (s.rip + 12#64) = true := by
    rw [h.empty_pc nil,BitVec.add_assoc];exact r.finish
  exact ⟨.parent (empty_path o.rip s a (h.empty_pc nil) h.live target (r.capturedCode h) r.auth),
    empty_exit r.placed h nil target⟩

theorem Resources.start (r : Resources o a) (h : Captured o s) (nz : (header o).count ≠ 0) :
    Path hasADX o.rip a s (parentTrace setup s) (prepared s) ∧
      RoundReady o 0 (entries o) G1.zero (prepared s) := by
  have pc := h.pc
  rw [if_neg nz] at pc
  have prep := prepare_effect o s h nz r.placed
  have data := setup_data (a := a) h.live pc (by rw [h.stack];exact r.setupRights)
  refine ⟨.parent ?_,RoundReady.start r.placed r.pool h prep⟩
  rw [← prepared_code]
  exact fragment_replay (off := 40) fragments.2.1 pc (r.capturedCode h) r.auth data
    (by rw [prepared_code];exact prep.live)

#print axioms Resources.capture
#print axioms Resources.capturedCode
#print axioms Resources.nil
#print axioms Resources.start

end Crypto.BlsAggregate.X86_64
