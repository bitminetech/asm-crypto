import Proofs.Secp256k1ECDH.RISCVRejectReplay
import Proofs.Secp256k1ECDH.RISCVPrepareMul

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Baseline (Region)

open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants dataGrants_append observations)
open Crypto.Secp256k1.PointAdd.RISCV64 (source destination copies read64_granted write64_granted)
open Crypto.Secp256k1.PointMul.RISCV64 (copy_grants liftPoly)
open Crypto.HMACSHA256 (regionSlice)

set_option maxRecDepth 18000
set_option maxHeartbeats 650000

theorem preserves_access (ops : List Op) (s : CPU) (a : Access)
    (h : a.permitted s.mem = true) : a.permitted (execute ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact h
  | cons op rest ih =>
    change a.permitted (execute rest (op.step s)).mem = true
    apply ih
    cases op with
    | core op => exact op.permitted_after s a h
    | shiftRight => exact h

private theorem scalar_store_rights (s : CPU)
    (allowed : ∀ i < 4, (Access.write (s.reg 2#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    DataGrants storeScalar s := by
  let p := execute (storeScalar.take 1) s
  let q := execute (storeScalar.take 2) s
  let r := execute (storeScalar.take 3) s
  have stable (n : Nat) (bound : n ≤ 3) : (execute (storeScalar.take n) s).reg 2#5 = s.reg 2#5 :=
    keeps_register _ s 2 (by
      have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
      rcases cases with rfl | rfl | rfl | rfl <;> decide +kernel)
  have atStage (n i : Nat) (bound : n ≤ 3) (fits : i < 4) :
      (Access.write ((execute (storeScalar.take n) s).reg 2#5 + BitVec.ofNat 64 (8 * i)) .double).permitted
        (execute (storeScalar.take n) s).mem = true := by
    rw [stable n bound]
    exact preserves_access _ _ _ (allowed i fits)
  refine ⟨?_, ?_, ?_, ?_, trivial⟩
  · change ((Access.write (s.reg 2#5 + 0#64) .double).permitted s.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨allowed 0 (by decide), rfl⟩
  · change ((Access.write (p.reg 2#5 + 8#64) .double).permitted p.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨atStage 1 1 (by decide) (by decide), rfl⟩
  · change ((Access.write (q.reg 2#5 + 16#64) .double).permitted q.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨atStage 2 2 (by decide) (by decide), rfl⟩
  · change ((Access.write (r.reg 2#5 + 24#64) .double).permitted r.mem && true) = true
    exact Bool.and_eq_true_iff.mpr ⟨atStage 3 3 (by decide) (by decide), rfl⟩

theorem setup_replay {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) (yes : valid (inputValue s) = true) :
    Replay (imagesAt base) (tested s) (observations setupMul (tested s)) (mulPrepared s) := by
  have front := (entry_replay c).append (gate_replay c)
  have stack := (native_gate c).stack.trans (enter_native c).sp
  have stores : DataGrants storeScalar (tested s) := by
    apply scalar_store_rights
    intro i hi
    have dest : (tested s).reg 2#5 + BitVec.ofNat 64 (8 * i) =
        (frame s).base + BitVec.ofNat 64 (992 + 8 * i) := (local_base stack (8 * i)).symm
    rw [dest]
    exact front.keeps_access _
      (write64_granted s.mem (frame s) c.memoryWrite c.frame_aligned _ (by omega) (by
        change 992 + 8 * i + 8 ≤ 1392
        omega))
  exact fragment_replay (inputs_checked base) (accepted_pc c yes)
    (front.keeps_code c.loaded) (front.keeps_exec (c.executable .main)) stores

end Crypto.Secp256k1.ECDH.RISCV64
