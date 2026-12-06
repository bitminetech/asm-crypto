import Proofs.Ed25519PublicKey.X86CallerPointRound
import Proofs.Ed25519PublicKey.X86CallerPointSlots
import Proofs.Ed25519PublicKey.X86CallerPointCoefficient

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.X25519.Mul.X86_64 (SpanOutside)

structure PointCoefficientLiteral (auth : Authority) (address : Val) (s : Cpu) : Prop where
  field : fieldAt s address = linkedTwiceCoefficient
  readonly : ∀ j : Fin 32, ¬auth.writable (address + BitVec.ofNat 64 j.val)

theorem PointCoefficientLiteral.follow {windows root auth address s t}
    (lit : PointCoefficientLiteral auth address s) (path : LinkedPath windows root auth s t) :
    PointCoefficientLiteral auth address t := by
  obtain ⟨_, trace⟩ := path
  have value := fieldAt_agrees s t address (fun j =>
    congrArg (fun byte : BitVec 8 => some (none, byte)) (trace.keepsReadOnly _ (lit.readonly j)))
  exact ⟨value.trans lit.field, lit.readonly⟩

structure CallerPointCoreReference (op : PointOperation) (s : Cpu) : Prop where
  slots : PointSlots op (pointOperands op (roundCallEntry op s))
  literal : CoefficientReads op (roundCallEntry op s)
  output : (pointOperands op (roundCallEntry op s)).regs.get .rbx =
    pointRoundStackFloor s + BitVec.ofNat 64 (roundResultOffset op)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 14000000 in
theorem callerPointCoreReference {windows root auth op s}
    (images : CallerRoundImages windows root auth s) (mem : PointRoundStack auth s) (live : s.ms = none)
    (dispatch : CallerPointRoundDispatch op (imageBase windows root .pointMul) auth s)
    (coeff : PointRoundCoefficient op (imageBase windows root .pointMul) auth s)
    (literal : op = .addition → PointCoefficientLiteral auth (imageBase windows root (pointRoutine op) + 3840#64) s) :
    CallerPointCoreReference op s := by
  let called := roundCallEntry op s
  let operands := pointOperands op called
  have offset := roundNativeOffsets windows root op
  obtain ⟨events, posted, _⟩ := mulRoundCall_linkedTracePublic (windows := windows) (base := root) op
    dispatch.args dispatch.args dispatch.native dispatch.native live live rfl rfl
  have call : LinkedPath windows root auth s called := ⟨events, posted⟩
  have linked := ((images.follow call).cores op)
  have atOffset : PointFieldLinked op (imageBase windows root .pointMul + roundTargetOffset op) auth called :=
    offset ▸ linked
  have input := pointRoundCoreEntry (mem.core op) dispatch live atOffset
  have entry : PointCoreEntryMemory op (imageBase windows root (pointRoutine op)) auth called := offset.symm ▸ input
  let setup := pointCoreEntry_fromMemory entry
  obtain ⟨ev, start, _, _⟩ := pointEntry_linkedTracePublic (windows := windows) (base := root) op
    setup.entry setup.entry rfl rfl rfl rfl (fun _ => rfl) entry.live entry.live
  have prelude : LinkedPath windows root auth called operands := ⟨ev, start⟩
  have data := pointRoundCoreFrame (mem.core op) dispatch live coeff atOffset (atOffset.follow prelude)
  have windowsAtEntry : PointFieldWindows op (imageBase windows root (pointRoutine op)) auth operands := offset.symm ▸ data
  have bound (h : op = .addition) := (literal h).follow (call.trans prelude)
  have constant := callerPointCoefficientReads (windows := windows) (root := root) windowsAtEntry setup.pc
    setup.live (fun h => (bound h).field) (fun h => (bound h).readonly)
  exact ⟨callerPointSlots_fromWindows windowsAtEntry, constant,
    setup.output.trans ((callerRoundCore_arguments dispatch live).1)⟩

end Crypto.Ed25519.PublicKey.X86_64
