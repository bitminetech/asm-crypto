import Proofs.KzgBatchInverse.ARMEntryTrace

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.FrInverse (encodeValue)


open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read caller_region_write)
variable {c : Context} {s t : State}
open Crypto.P256.ModAdd.ARM64 (ReadBlock WriteBlock readLimbs writeLimbs)
theorem Ready.unitReadable (h : Ready c s) : ReadBlock s.mem (oneAddress c.base) := by
  have r := caller_region_read _ _ h.oneValid h.oneRead
  have first := r 0 8 (by change 8 ≤ 32;decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl,BitVec.add_zero] at first
  exact ⟨first,r 8 8 (by change 8 + 8 ≤ 32;decide),r 16 8 (by change 16+8 ≤ 32;decide),
    r 24 8 (by change 24+8 ≤ 32;decide)⟩

theorem Ready.initialWrite (h : Ready c s) (b : Begun c s) : WriteBlock s.mem s.sp := by
  rw [b.stack]
  exact h.writable h.layout.product (fun p hp => .inl (h.layout.good.blocks.2.2.2.1 p hp))

theorem Ready.configure (h : Ready c s) (b : Begun c s) :
    Setup c.base s (runDecoded setup s) := by
  exact setup_effect c.base s b.pc h.oneValid (by rw [b.stack];exact h.layout.product.valid)
    (by rw [b.stack];exact h.oneApart) h.unitReadable (h.initialWrite b)

theorem Ready.seed (h : Ready c s) (b : Begun c s) (k : Setup c.base s t) :
    Stored c.frame.product (view s) (view t) (encodeValue Fr.one) := by
  rw [← h.oneValue]
  unfold view
  rw [k.memory,b.stack]
  exact stored_limbs _ _ h.layout.product.valid rfl (readLimbs s.mem c.one.base)

theorem Active.configure (h : Active c s) (b : Begun c s) :
    c.Path s (decodedEvents setup s) (runDecoded setup s) ∧
    Cursor c 0 76 (runDecoded setup s) ∧
    Stored c.frame.product (view s) (view (runDecoded setup s)) (encodeValue Fr.one) := by
  have k := h.ready.configure b
  have path : c.Path s (decodedEvents setup s) (runDecoded setup s) :=
    segment setup_ok b.pc h.ready.code (k.live.trans b.live)
  have store := h.ready.seed b k
  have g := h.ready.layout.good.blocks
  exact ⟨path,⟨⟨k.live.trans b.live,k.stack.trans b.stack,k.dest.trans b.dest,k.source.trans b.source,
    k.count.trans b.count,k.index⟩,h.stack path store.frame g.2.2.2.1 g.2.2.2.2.2.1,k.pc⟩,store⟩

end Crypto.Kzg.BatchInverse.ARM64
