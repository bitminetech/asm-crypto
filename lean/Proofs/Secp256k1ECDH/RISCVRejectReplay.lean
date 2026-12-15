import Proofs.Secp256k1ECDH.RISCVEntryGrants

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute DataGrants observations)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted)
open Crypto.Secp256k1.PointMul.RISCV64 (restoreCode restore_grants)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)

set_option maxRecDepth 17500
set_option maxHeartbeats 550000

theorem gate_replay {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    Replay (imagesAt base) (entered s) (observations gate (entered s)) (tested s) := by
  have entry := entry_replay c
  have pc : (entered s).pc = base + 342#64 := by rw [(enter_native c).pc, c.pc]
  have table : (entered s).pc + 0x266a#64 = (constants base).base + 104#64 := by
    unfold constants
    rw [pc]
    bv_omega
  have allowed (i : Nat) (bound : i < 4) :
      (Access.read ((entered s).pc + 0x266a#64 + BitVec.ofNat 64 (8 * i)) .double).permitted (entered s).mem = true := by
    rw [table, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.keeps_access _
      (read64_granted s.mem (constants base) c.tableRead c.tableAligned (104 + 8 * i) (by omega) (by
        change 104 + 8 * i + 8 ≤ 400
        omega))
  have first : (Access.read ((entered s).pc + 0x266a#64) .double).permitted (entered s).mem = true := by
    have initial : (Access.read ((entered s).pc + 0x266a#64 + 0#64) .double).permitted (entered s).mem = true := allowed 0 (by decide)
    rwa [BitVec.add_zero] at initial
  have data : DataGrants gate (entered s) :=
    gate_grants (entered s) first (allowed 1 (by decide)) (allowed 2 (by decide)) (allowed 3 (by decide))
  change Replay (imagesAt base) (entered s) (observations gate (entered s)) (execute gate (entered s))
  exact fragment_replay (validation_checked base) pc (entry.keeps_code c.loaded)
    (entry.keeps_exec (c.executable .main)) data

theorem rejected_replay {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s)
    (invalid : valid (inputValue s) = false) :
    Replay (imagesAt base) s
      ((prefixEvents s ++ observations gate (entered s)) ++ observations restoreCode (tested s))
      (rejected s) ∧ Rejected s (rejected s) := by
  have thru := (entry_replay c).append (gate_replay c)
  obtain ⟨pc, result⟩ := rejected_returns c invalid
  have stack : (tested s).reg 2#5 = s.reg 2#5 - 400#64 := (native_gate c).stack.trans (enter_native c).sp
  have allowed : DataGrants restoreCode (tested s) := by
    apply restore_grants
    intro slot inside
    have inRange : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
    have bound := inRange slot inside
    have address : frameSlotAddress 288 (tested s) slot =
      (frame s).base + BitVec.ofNat 64 (1280 + 8 * slot.index) := by
      unfold frameSlotAddress savedOffset frame stackRegion
      rw [stack]
      simp only [BitVec.ofNat_add]
      bv_omega
    rw [address]
    exact thru.keeps_access _
      (read64_granted s.mem (frame s) c.memoryRead c.frame_aligned _ (by omega) (by
        change 1280 + 8 * slot.index + 8 ≤ 1392
        omega))
  have suffix : Replay (imagesAt base) (tested s) (observations restoreCode (tested s))
      (execute restoreCode (tested s)) :=
    fragment_replay (return_checked base) pc (thru.keeps_code c.loaded)
      (thru.keeps_exec (c.executable .main)) allowed
  exact ⟨thru.append suffix, result⟩

end Crypto.Secp256k1.ECDH.RISCV64
