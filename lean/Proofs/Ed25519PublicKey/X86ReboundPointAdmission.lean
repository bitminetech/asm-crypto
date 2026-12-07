import Proofs.Ed25519PublicKey.X86PublicPointAdmission
import Proofs.Ed25519PublicKey.X86ReboundRootPhase

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline

theorem Replay.keepsPointImages {windows base auth s out events}
    (path : Replay windows base auth s events out) (images : CallerRoundImages windows base auth s) :
    CallerRoundImages windows base auth out := by
  refine ⟨path.keepsText images.pointText images.pointCode, images.pointCode, ?_⟩
  intro op
  have m := images.cores op
  refine ⟨path.keepsText m.text m.code, m.code, ?_, m.fieldCode⟩
  intro field
  have before := m.fields field
  rw [nativeLoaded] at before ⊢
  exact path.keepsText before (m.fieldCode field)

theorem reboundPointAdmission {windows base auth root expanded seed events}
    (mem : PublicPointMemory windows base auth root) (top : PublicKeyEntryMemory base auth root)
    (call : PointCallResult base root expanded seed)
    (path : Replay windows base auth root events (pointCallEntry expanded)) :
    PointMulCallerMemory windows base auth (pointCallEntry expanded) :=
  publicPoint_fromLinkedImages mem top (path.keepsPointImages mem.images) call.pc call.live call.stack
    call.scalar call.output call.table call.link

end Crypto.Ed25519.PublicKey.X86_64.Rebound
