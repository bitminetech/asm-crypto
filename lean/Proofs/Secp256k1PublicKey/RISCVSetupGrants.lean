import Proofs.Secp256k1PublicKey.RISCVRejectReplay
import Proofs.Secp256k1PublicKey.RISCVPreparedMemory

namespace Crypto.Secp256k1.PublicKey.RISCV64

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

theorem setup_replay {base : Addr} {s : CPU} (c : Invocation base s) (yes : valid (inputValue s) = true) :
    Replay (imagesAt base) (tested s) (observations setupMul (tested s)) (mulPrepared s) := by
  have front := (entry_replay c).append (gate_replay c)
  have stack := (native_gate c).stack.trans (enter_native s).sp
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
  have location (t : CPU) (z : Addr) : DataGrants (locate z) t := ⟨rfl, rfl, trivial⟩
  have append (xs ys : List Op) (t : CPU) :
      execute (xs ++ ys) t = execute ys (execute xs t) := by simp only [execute, List.foldl_append]
  have copy (ops : List Op) (shape : PointAdd.RISCV64.CopyLayout) (off dst n : Nat)
      (srcAligned : off % 8 = 0) (dstAligned : dst % 8 = 0)
      (srcFits : off + 8 * n ≤ 368) (dstFits : dst + 8 * n ≤ 1392)
      (src : (source shape (execute ops (tested s))).base = (constants base).base + BitVec.ofNat 64 off)
      (out : (destination shape (execute ops (tested s))).base = (frame s).base + BitVec.ofNat 64 dst) :
      DataGrants (liftPoly (copies shape n)) (execute ops (tested s)) := by
    apply copy_grants
    · intro i hi
      rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply preserves_access
      exact front.keeps_access _
        (read64_granted s.mem (constants base) c.tableRead c.tableAligned _ (by omega) (by
          change off + 8 * i + 8 ≤ 368
          omega))
    · intro i hi
      rw [out, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply preserves_access
      exact front.keeps_access _
        (write64_granted s.mem (frame s) c.memoryWrite c.frame_aligned _ (by omega) (by
          change dst + 8 * i + 8 ≤ 1392
          omega))
  obtain ⟨gen, genDst⟩ := generator_ranges c yes
  obtain ⟨unit, unitDst⟩ := unit_ranges c yes
  have genGrant : DataGrants (liftPoly (copies copyGenerator 8)) (generatorLocated s) := by
    rw [show generatorLocated s = execute (storeScalar ++ locate (-0x3bc#64)) (tested s) from (append _ _ _).symm]
    apply copy _ _ 208 1024 8 <;> try decide
    · simpa only [append] using congrArg Region.base gen
    · simpa only [append] using congrArg Region.base genDst
  have unitGrant : DataGrants (liftPoly (copies copyUnit 4)) (unitLocated s) := by
    rw [show unitLocated s = execute (storeScalar ++ locate (-0x3bc#64) ++ liftPoly (copies copyGenerator 8) ++
      locate (-0x4c4#64)) (tested s) from by simp only [append, unitLocated, generatorCopied, generatorLocated, scalarSaved]]
    apply copy _ _ 40 1088 4 <;> try decide
    · simpa only [append] using congrArg Region.base unit
    · simpa only [append] using congrArg Region.base unitDst
  have rights : DataGrants setupMul (tested s) := by
    simp only [setupMul, dataGrants_append, append]
    exact ⟨⟨⟨⟨stores, location _ _⟩, genGrant⟩, location _ _⟩, unitGrant⟩
  rw [← prepared_from_setup]
  exact fragment_replay (inputs_checked base) (accepted_pc c yes)
    (front.keeps_code c.loaded) (front.keeps_exec (c.executable .main)) rights

end Crypto.Secp256k1.PublicKey.RISCV64
