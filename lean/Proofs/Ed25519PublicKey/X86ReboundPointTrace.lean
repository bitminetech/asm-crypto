import Proofs.Ed25519PublicKey.X86ReboundEncodeDispatch
import Proofs.Ed25519PublicKey.X86PointMulPublicTrace

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess SeedCallPlacement)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 8192 in
theorem reboundPoint_matched {windows base auth rootS rootT outS outT seedS seedT}
    (a : ReboundPointReference windows base auth rootS outS seedS)
    (b : ReboundPointReference windows base auth rootT outT seedT)
    (p : PointCallResult base rootS outS seedS) (q : PointCallResult base rootT outT seedT)
    (sp : rootS.regs.get .rsp = rootT.regs.get .rsp) :
    ∃ events,
      Replay windows base auth (pointCallEntry outS) events (mulReturned (pointCallEntry outS)) ∧
      Replay windows base auth (pointCallEntry outT) events (mulReturned (pointCallEntry outT)) ∧
      events.length ≤ 256 * 262848 + 256 := by
  have spEq := p.stack.trans ((congrArg (· - 256#64) sp).trans q.stack.symm)
  have destEq := p.output.trans ((congrArg (· - 184#64) sp).trans q.output.symm)
  obtain ⟨events, first, second, size⟩ := pointMul_linkedTracePublic_count a.full.placement
    b.full.placement a.math b.math a.full.mathReturn b.full.mathReturn (p.pc.trans q.pc.symm)
    spEq (p.table.trans q.table.symm) destEq p.live q.live
    (fun i fit => (a.scalarAddress i fit).trans ((congrArg (· - 248#64) sp).trans (b.scalarAddress i fit).symm))
  exact ⟨events, .fromLinked first, .fromLinked second, size⟩

set_option maxRecDepth 8192 in
theorem reboundPoint_enterEncoder {windows base auth root expanded seed events}
    (rootEntry : PublicKeyEntryMemory base auth root)
    (point : ReboundPointReference windows base auth root expanded seed)
    (dispatch : PointCallResult base root expanded seed)
    (path : Replay windows base auth root events (mulReturned (pointCallEntry expanded)))
    (images : loaded encodeImage (base + 4688#64) root)
    (code : CodeAuthority encodeImage (base + 4688#64) auth) :
    let parent := mulReturned (pointCallEntry expanded)
    let prepared := run publicKeyEncodeArgs parent
    let called := step (seedCall reboundEncodeDisplacement) prepared
    ReboundEncodeDispatch windows base auth root called ∧
      PublicAccess base auth parent publicKeyEncodeArgs ∧
      SeedCallPlacement publicKeyImage base auth prepared 61 reboundEncodeDisplacement ∧
      Replay windows base auth parent
        (observeScalarCode publicKeyEncodeArgs parent ++
          [(prepared.rip, seedCall reboundEncodeDisplacement, seedCallAccess prepared)]) called := by
  have pc := point.full.linkedReturn.trans dispatch.link
  have stackPosition (p : Val) : p - 256#64 + 8#64 = p - 248#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have sp := point.full.stack.trans ((congrArg (· + 8#64) dispatch.stack).trans (stackPosition _))
  have dst := (point.full.registers ⟨0, by decide⟩).trans dispatch.destination
  exact reboundEncoder_dispatch rootEntry path pc sp dst point.full.live images code

end Crypto.Ed25519.PublicKey.X86_64.Rebound
