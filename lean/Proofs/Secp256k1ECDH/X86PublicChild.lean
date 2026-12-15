import Proofs.Secp256k1ECDH.X86PublicReject

namespace Crypto.Secp256k1.ECDH.X86_64

open Crypto.Secp256k1.PublicKey (orderWords valid)
open X86
open Crypto.ChaCha20.X86_64 (execute)
set_option maxRecDepth 23000
set_option maxHeartbeats 5000000

theorem Child.events_public (child : Child) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    child.events s = child.events t := by
  have prepPC : (child.prepared s).rip = (child.prepared t).rip := by
    cases child <;> simp [Child.prepared, Child.arguments, execute,
      Crypto.Secp256k1.PointAffine.X86_64.address_state,
      Crypto.Secp256k1.PointAffine.X86_64.withArgument, liveS, liveT, BitVec.add_assoc, pc]
  have seen (cpu : Cpu) (dst : GPR) (off : Val) (width : Nat) :
      observes cpu (Crypto.P256.PointLoad.X86_64.addressArgument dst .rsp off width) = some [] := rfl
  have args : parentTrace child.arguments s = parentTrace child.arguments t := by
    cases child <;> simp only [Child.arguments, parentTrace, seen, Option.getD_some,
      Crypto.Secp256k1.PointAffine.X86_64.address_state,
      Crypto.Secp256k1.PointAffine.X86_64.withArgument, liveS, liveT, BitVec.add_assoc, pc]

  simp only [Child.events, args, prepPC, sp]
end Crypto.Secp256k1.ECDH.X86_64
