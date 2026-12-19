import Proofs.Secp256k1PointMul.RISCVNative
import Proofs.Secp256k1Sign.RISCVReplay

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (execute DataGrants dataGrants_append observations)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.Poly1305.RISCV64 (CodeGrants frameSlotAddress savedOffset)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted)
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.ARM64.Imported (caller_region_read)

set_option maxRecDepth 30000
set_option maxHeartbeats 2800000

structure BoundCode (base : Addr) (s : CPU) : Prop where
  loaded : Loaded (program base) s.mem
  exec : CodeGrants SignImage.RISCV64.instructions base s
  frameAligned : (frame s).base.toNat % 8 = 0
  tableAligned : (orderPool base).base.toNat % 8 = 0

private theorem frame_read {s : CPU} {p : Addr} {w : Crypto.RISCV64.Width}
    (h : (Access.read p w).permitted s.mem = true) :
    (Access.read p w).permitted (framed s).mem = true := by
  rw [framed, (save_effect s).2.2]
  simp only [Access.permitted, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, writeWords_canRead _ _ _ _ _ _ h.2⟩

private theorem input_grants {base : Addr} {s u : CPU} (c : Initial base s) (ptr : Pointed base s u) :
    DataGrants (loadInput .key) u := by
  rw [show loadInput .key = ECDH.RISCV64.loadScalar by decide +kernel]
  apply ECDH.RISCV64.scalar_grants
  intro i fits
  rw [show u.reg 9#5 = s.reg 10 from ptr.key, ptr.memory]
  apply frame_read
  have right := caller_region_read s.mem (input s) c.keyRead.valid c.keyRead.read i 1
    (by change i + 1 ≤ 32; omega)
  simpa only [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one, beq_self_eq_true,
    Bool.true_and] using right

attribute [local irreducible] execute framed pointed tested

private theorem table_grants {base : Addr} {s u : CPU} (c : Initial base s) (h : BoundCode base s)
    (ptr : Pointed base s u) : DataGrants gate (execute (loadInput .key) u) := by
  let t := execute (loadInput .key) u
  have r : InputRead .key u t := read_input _ _
  have allowed (i : Nat) (hi : i < 4) :
      (Access.read (t.reg 25 + BitVec.ofNat 64 (8 * i)) .double).permitted t.mem = true := by
    rw [r.memory, ptr.memory, r.saved _ (by decide) (by decide) (by decide) (by decide) (by decide),
      ptr.table]
    apply frame_read
    exact read64_granted s.mem (orderPool base) c.tableRead h.tableAligned _ (by omega)
      (by change 8 * i + 8 ≤ 32; omega)
  have first : (Access.read (t.reg 25) .double).permitted t.mem = true := by
    have a : (Access.read (t.reg 25 + 0#64) .double).permitted t.mem = true := allowed 0 (by decide)
    rwa [BitVec.add_zero] at a
  exact gate_grants t first (allowed 1 (by decide)) (allowed 2 (by decide)) (allowed 3 (by decide))

theorem entry_grants {base : Addr} {s : CPU} (c : Initial base s) (h : BoundCode base s) :
    DataGrants prefixCode s := by
  have ptr := pointed_effect c
  have pointer : DataGrants pointers (framed s) := ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩
  have key := input_grants c ptr
  have table := table_grants c h ptr
  unfold pointed framed at key table
  unfold framed at pointer
  simp only [prefixCode, dataGrants_append, run_append]
  exact ⟨⟨⟨save_grants _ h.frameAligned c.frameWrite, pointer⟩, key⟩, table⟩

theorem entry_replay {base : Addr} {s : CPU} (c : Initial base s) (h : BoundCode base s) :
    Replay (program base) s (observations prefixCode s) (tested s) := by
  have pc : s.pc = (program base).address () + BitVec.ofNat 64 0 := by
    change s.pc = base + 0#64
    rw [BitVec.add_zero, c.pc]
  unfold tested
  exact fragment_replay (prefix_checked base) pc h.loaded h.exec (entry_grants c h)

theorem rejected_replay {base : Addr} {s : CPU} (c : Initial base s) (h : BoundCode base s)
    (bad : valid (inputValue s) = false) :
    Replay (program base) s (observations prefixCode s ++ observations restoreCode (tested s))
      (rejected s) ∧ Rejected s (rejected s) := by
  have front := entry_replay c h
  obtain ⟨pc, result⟩ := rejected_returns c bad
  have allowed : DataGrants restoreCode (tested s) := by
    apply restore_grants
    intro slot inside
    have bounds : ∀ i ∈ frameSlots, i.index < 13 := by decide +kernel
    have bound := bounds slot inside
    have sp : (tested s).reg 2#5 = (frame s).base := (decision c).stack
    unfold frameSlotAddress savedOffset
    rw [sp]
    exact front.keeps_access _ (read64_granted s.mem (frame s) c.frameRead h.frameAligned _
      (by omega) (by change 1008 + 8 * slot.index + 8 ≤ 1120; omega))
  have suffix : Replay (program base) (tested s) (observations restoreCode (tested s))
      (execute restoreCode (tested s)) :=
    fragment_replay (closing_checked base) pc (front.keeps_code h.loaded)
      (front.keeps_exec h.exec) allowed
  exact ⟨front.append suffix, result⟩

theorem linked_rejected_pair {base : Addr} {s t : CPU} (c : Initial base s) (d : Initial base t)
    (hs : BoundCode base s) (ht : BoundCode base t)
    (sp : s.reg 2 = t.reg 2) (key : s.reg 10 = t.reg 10)
    (badS : valid (inputValue s) = false) (badT : valid (inputValue t) = false) :
    ∃ events, Replay (program base) s events (rejected s) ∧ Replay (program base) t events (rejected t) ∧
      events.length ≤ 1024 ∧ Rejected s (rejected s) ∧ Rejected t (rejected t) := by
  obtain ⟨left, rs⟩ := rejected_replay c hs badS
  obtain ⟨right, rt⟩ := rejected_replay d ht badT
  rw [← (rejected_pair c d sp key badS badT).1] at right
  exact ⟨_, left, right, by rw [List.length_append,PointMul.RISCV64.observations_length,PointMul.RISCV64.observations_length]; decide +kernel, rs, rt⟩

end Crypto.Secp256k1.Sign.RISCV64
