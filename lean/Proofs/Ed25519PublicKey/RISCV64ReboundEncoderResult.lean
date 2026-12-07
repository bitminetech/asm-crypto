import Proofs.Ed25519PublicKey.RISCV64ReboundEncoderReference
import Proofs.Ed25519PublicKey.RISCV64ReboundEncoderMemory
import Proofs.Ed25519PublicKey.RISCV64ReboundEncoderView

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64 (reservedStack PublicFlow)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Baseline (BorrowScope)
open Crypto.Ed25519.PublicKey (encode CallerGeometry)
open Crypto.X25519.Invert (exponentWord)

structure ReboundEncoderResult (s : CPU) where
  placement : EncodePlacement s
  referencePlacement : EncodeReferencePlacement s
  powerFrame : SavedCallerReturn (encodePowerEntry s) (powerCopied (encodePowerEntry s))
  abi : PointCoreABI s (encodeReturned s)
  output : fieldAt (encodeReturned s) (s.reg 10#5) = encode (encodingPoint s).point

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem reboundEncoder_result {root s : CPU} {scope : BorrowScope}
    (v : ReboundEncoderView root s)
    (geometry : CallerGeometry .rvLinux root.pc (root.reg 2#5) (root.reg 10#5) (root.reg 11#5))
    (even : root.pc.toNat % 2 = 0)
    (path : BorrowedPhase scope.protected root s)
    (run : CallerEncodeResult scope s)
    (readonly : ∀ i : Fin 4, ∀ j : Fin 8,
      let b := root.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ((root.mem.perm b).w && !(root.mem.perm b).x) = false)
    (table : ∀ i : Fin 4, root.mem.read64 (root.pc + 6152#64 + BitVec.ofNat 64 (8 * i.val)) = exponentWord i.val) :
    Nonempty (ReboundEncoderResult s) := by
  obtain ⟨place, _, _, xEven, yEven, flow⟩ := run
  have cpuEven : s.pc.toNat % 2 = 0 := by rw [v.pc]; exact forwardEven _ _ even (by decide)
  have link : (s.reg 1#5).toNat % 2 = 0 := by rw [v.link]; exact forwardEven _ _ even (by decide)
  let operands := encoderOperands_fromFlow s flow
  have geom := reboundEncodeBounds v.stack v.point v.dest geometry
  have binding := reboundPowerTable path v.pc v.stack geometry readonly operands table
  let ref := reboundEncoder_reference s cpuEven flow geom binding xEven yEven
  have powerEven := encodePowerEntry_pcEven s cpuEven
  have copied := encoderPowerGeometry s flow operands geom.point
  have form := powerSavedCallerReturn_fromCallerStack (encodePowerEntry s) powerEven
    (encodePowerEntry_linkEven s cpuEven) (operands.powerOutput.trans operands.powerSP.symm) copied.snapshot
  have abi := callerEncoder_abi s flow geom powerEven xEven yEven link
  exact ⟨⟨place, ref, form, abi, encodeReturned_reference s ref⟩⟩

theorem reboundEncoderTrace_matched {s t : CPU} {scope : BorrowScope}
    (l : ReboundEncoderResult s) (r : ReboundEncoderResult t)
    (ls : ScopedPermissions scope s.mem) (rs : ScopedPermissions scope t.mem)
    (same : PublicFlow [0, 2, 10, 11] s t) :
    ∃ es, BorrowedSailTrace scope.protected s es (encodeReturned s) ∧
      BorrowedSailTrace scope.protected t es (encodeReturned t) ∧ es.length ≤ 255 * 8256 + 16768 :=
  encode_sailTracePublic_count l.placement r.placement l.referencePlacement r.referencePlacement
    ls rs same l.powerFrame r.powerFrame

end Crypto.Ed25519.PublicKey.RISCV64
