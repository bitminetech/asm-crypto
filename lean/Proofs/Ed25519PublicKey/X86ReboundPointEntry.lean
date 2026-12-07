import Proofs.Ed25519PublicKey.X86ReboundRootPhase
import Proofs.Ed25519PublicKey.X86CallerPointEntry

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem pointFrameOffset (p : Val) : p - 256#64 - 48#64 - 392#64 = p - 1416#64 + 720#64 := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem reboundPointEntryFromCaller {windows base auth root expanded seed events}
    (parent : RootSHAResources windows base auth root)
    (input : PointCallResult base root expanded seed)
    (path : Replay windows base auth root events (pointCallEntry expanded))
    (image : loaded pointMulImage (base + 2640#64) root)
    (code : CodeAuthority pointMulImage (base + 2640#64) auth)
    (table : ∀ j < 128, canonical (base + 7352#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (base + 7352#64 + BitVec.ofNat 64 j)) :
    PointMulEntryMemory (base + 2640#64) auth (pointCallEntry expanded) := by
  let entry := pointCallEntry expanded
  have stack : callerStack entry 392#64 = (parentFrame root).base + 720#64 := by
    unfold callerStack
    rw [show entry.regs.get .rsp = _ from input.stack]
    exact pointFrameOffset _
  refine ⟨path.keepsText image code, code, input.pc, input.live, ?_, ?_⟩
  · intro j inside
    have address : (parentFrame root).Contains (callerStack entry 392#64 + BitVec.ofNat 64 j) := by
      rw [stack, BitVec.add_assoc, ← show BitVec.ofNat 64 720 = 720#64 from rfl, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ parent.stackValid _ (by change 720 + j < 1416; omega)
    exact ⟨parent.stackCanonical _ address, parent.stackWrite _ address⟩
  · intro j inside
    rw [show entry.regs.get .rdx = _ from input.table]
    exact table j inside

end Crypto.Ed25519.PublicKey.X86_64.Rebound
