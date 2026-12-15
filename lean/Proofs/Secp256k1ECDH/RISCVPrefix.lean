import Proofs.Secp256k1PointMul.RISCVNative
import Proofs.Secp256k1ECDH.RISCVRejectReplay
import Proofs.Secp256k1ECDH.RISCVPeer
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

open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.Secp256k1.PointMul.RISCV64 (restore_effect)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell caller_region_read)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 1600000

attribute [local irreducible] LiftX.lift initialKey

structure PeerRejected (s t : CPU) : Prop where
  status : t.reg 10#5 = 5#64
  pc : t.pc = s.reg 1#5
  stack : t.reg 2#5 = s.reg 2#5
  savedRegs : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p

theorem peer_rejected {base : Addr} {s u : CPU} (c : Initial base s)
    {events} (thru : Replay (imagesAt base) s events u) (ready : PeerResult base s u)
    (bad : basePoint (initialKey s) = none) :
    Replay (imagesAt base) s (events ++ observations restoreCode u) (execute restoreCode u) ∧
      PeerRejected s (execute restoreCode u) := by
  have h := ready.value
  rw [bad] at h
  change u.pc = base + 748#64 ∧ u.reg 10#5 = 5#64 at h
  have pc := h.1
  have stack := ready.sp
  have allowed : DataGrants restoreCode u := by
    apply restore_grants
    intro slot inside
    have inRange : ∀ slot ∈ frameSlots, slot.index < 13 := by decide +kernel
    have bound := inRange slot inside
    have address : frameSlotAddress 288 u slot =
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
  have suffix : Replay (imagesAt base) u (observations restoreCode u)
      (execute restoreCode u) :=
    fragment_replay (return_checked base) pc (thru.keeps_code c.loaded)
      (thru.keeps_exec (c.executable .main)) allowed
  have restored := restore_effect s u ready.sp c.returnAligned (ready.words c)
  have status : (execute restoreCode u).reg 10#5 = u.reg 10#5 :=
    keeps_register restoreCode u 10 (by decide +kernel)
  refine ⟨thru.append suffix,status.trans h.2,restored.returns,restored.stack,restored.saved,?_⟩
  intro p away
  rw [restored.memory]
  exact ready.outside p away

abbrev completePrefix (s u : CPU) (events : List (List Access)) (q : PointMul.Point) : Prefix s :=
  ⟨execute loadScalar u,events ++ observations loadScalar u,q⟩

theorem peer_accepted {base : Addr} {s u : CPU} (c : Initial base s)
    {events} (run : Replay (imagesAt base) s events u) (before : PeerResult base s u)
    (bound : events.length ≤ LiftX.RISCV64.stepBound + 72) {q : PointMul.Point} (ok : basePoint (initialKey s) = some q) :
    @Invocation base s (completePrefix s u events q) := by
  have h := before.value
  rw [ok] at h
  dsimp only at h
  have grants : DataGrants loadScalar u := by
    apply scalar_grants
    intro i fits
    rw [before.input]
    apply run.keeps_access
    have right := caller_region_read s.mem (input s) c.inputRead.valid c.inputRead.read i 1
      (by change i + 1 ≤ 32; omega)
    simpa only [Access.permitted,Crypto.RISCV64.Width.bytes,Nat.mod_one,beq_self_eq_true,Bool.true_and] using right
  have leaf := fragment_replay (key_checked base) h.1 (run.keeps_code c.loaded)
    (run.keeps_exec (c.executable .main)) grants
  have k := read_scalar u
  have state : Entered s (execute loadScalar u) := by
    refine ⟨?_,k.input.trans before.input,k.output.trans before.output,k.stack.trans before.sp,?_,?_,?_,?_⟩
    · rw [read_scalar_value,before.input]
      have same : octets u.mem (s.reg 11#5) 32 = octets s.mem (s.reg 11#5) 32 := by
        unfold octets
        apply List.map_congr_left
        intro i hi
        have addr := caller_region_contains_offset (input s) c.inputRead.valid i (List.mem_range.mp hi)
        have stable := before.outside _ (fun near => c.frameInput _ ⟨near,addr⟩)
        exact congrArg UInt8.ofBitVec (read8_of_cell _ stable)
      change EthLib.Base.ByteOrder.ofBE (octets u.mem (s.reg 11#5) 32) =
        EthLib.Base.ByteOrder.ofBE (octets s.mem (s.reg 11#5) 32)
      rw [same]
    · rw [k.pc,h.1,BitVec.add_assoc,c.pc]
      rfl
    · rw [k.memory]; exact before.outside
    · rw [k.memory]; exact before.spills
    · rw [k.memory]; exact before.words c
  letI : Prefix s := completePrefix s u events q
  refine ⟨c,run.append leaf,state,?_,ok,?_⟩
  · change (events ++ observations loadScalar u).length ≤ LiftX.RISCV64.stepBound + 160
    rw [List.length_append,PointMul.RISCV64.observations_length]
    exact Nat.add_le_add_right bound 88
  · change PointAdd.RISCV64.pointAt (execute loadScalar u) _ = _
    unfold PointAdd.RISCV64.pointAt
    rw [k.memory]
    exact h.2

end Crypto.Secp256k1.ECDH.RISCV64
