import Proofs.Secp256k1PublicKey.RISCVRejected
import Proofs.Secp256k1PointMul.RISCVBoundaryGrants
import Proofs.AES128GHASH.RISCV64.DataGrants

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access Width)
open Crypto.RISCV64.Linked (Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute DataGrants dataGrants_append observations)
open Crypto.Secp256k1.PointMul.RISCV64 (save_grants)
open Crypto.Secp256k1.PointAdd.RISCV64 (write64_granted)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.ARM64.Imported (caller_region_read)
open AES128GHASH.RV64 (GhashOp OperandGrants LoadRegs load_be_grants)

set_option maxRecDepth 18000
set_option maxHeartbeats 450000

theorem Invocation.frame_aligned {base : Addr} {s : CPU} (c : Invocation base s) :
    (frame s).base.toNat % 8 = 0 := by
  have align := stackRegion_aligned (s.reg 2#5) 1392 c.stackAligned (by decide) c.stackAvailable
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_of_mod_eq_zero align))

private theorem save_rights {base : Addr} {s : CPU} (c : Invocation base s) :
    DataGrants PointMul.RISCV64.saveCode s := by
  apply save_grants
  intro j
  have address : s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * j.val) =
      (frame s).base + BitVec.ofNat 64 (1280 + 8 * j.val) := by
    unfold frame stackRegion
    rw [BitVec.ofNat_add]
    bv_omega
  rw [address]
  exact write64_granted s.mem (frame s) c.memoryWrite c.frame_aligned _ (by omega) (by
    have bound := j.isLt
    change 1280 + 8 * j.val + 8 ≤ 1392
    omega)

theorem load_grants_lift (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU)
    (h : OperandGrants (ops.map GhashOp.aes) s) : DataGrants (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons i rest ih => exact ⟨h.1, ih (i.step s) h.2⟩

private theorem scalar_grants (s : CPU)
    (canRead : ∀ i < 32, (Access.read (s.reg 9#5 + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    DataGrants loadScalar s := by
  have word (t : CPU) (dest : Reg) (off : Nat) (fits : off + 8 ≤ 32)
      (layout : LoadRegs dest 9#5 31#5) (ptr : t.reg 9#5 = s.reg 9#5) (memory : t.mem = s.mem) :
      DataGrants (loadLimb dest off) t := by
    unfold loadLimb
    apply load_grants_lift
    apply load_be_grants t dest 9#5 31#5 _ layout
    intro i inside
    rw [ptr, memory, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact canRead (off + i) (by omega)
  let a := execute (loadLimb 17 0) s
  let b := execute (loadLimb 16 8) a
  let d := execute (loadLimb 15 16) b
  have ra : ReadLimb 17 0 s a := read_limb s 17 0 (by constructor <;> decide +kernel)
  have rb : ReadLimb 16 8 a b := read_limb a 16 8 (by constructor <;> decide +kernel)
  have rd : ReadLimb 15 16 b d := read_limb b 15 16 (by constructor <;> decide +kernel)
  have append (xs ys : List Op) (t : CPU) : execute (xs ++ ys) t = execute ys (execute xs t) := by
    simp only [execute, List.foldl_append]
  simp only [loadScalar, dataGrants_append, append]
  change ((DataGrants (loadLimb 17 0) s ∧ DataGrants (loadLimb 16 8) a) ∧
    DataGrants (loadLimb 15 16) b) ∧ DataGrants (loadLimb 14 24) d
  exact ⟨⟨⟨word s 17 0 (by decide) (by constructor <;> decide +kernel) rfl rfl,
    word a 16 8 (by decide) (by constructor <;> decide +kernel) ra.source ra.memory⟩,
    word b 15 16 (by decide) (by constructor <;> decide +kernel) (rb.source.trans ra.source) (rb.memory.trans ra.memory)⟩,
    word d 14 24 (by decide) (by constructor <;> decide +kernel) (rd.source.trans (rb.source.trans ra.source))
      (rd.memory.trans (rb.memory.trans ra.memory))⟩

theorem entry_grants {base : Addr} {s : CPU} (c : Invocation base s) : DataGrants entryCode s := by
  have save := save_effect s
  have ptr := pointer_effect (saved s)
  have pointerRight : DataGrants pointPointers (saved s) := ⟨rfl, rfl, trivial⟩
  have append (xs ys : List Op) (t : CPU) : execute (xs ++ ys) t = execute ys (execute xs t) := by
    simp only [execute, List.foldl_append]
  simp only [entryCode, dataGrants_append, append]
  refine ⟨⟨save_rights c, pointerRight⟩, ?_⟩
  change DataGrants loadScalar (pointed s)
  apply scalar_grants
  intro i hi
  rw [show (pointed s).reg 9#5 = s.reg 10#5 from ptr.input.trans save.input, show (pointed s).mem = (saved s).mem from ptr.mem]
  change ((s.reg 10#5 + BitVec.ofNat 64 i).toNat % 1 == 0 &&
    (saved s).mem.canRead (s.reg 10#5 + BitVec.ofNat 64 i) 1) = true
  simp only [Nat.mod_one, beq_self_eq_true, Bool.true_and]
  rw [save.memory]
  apply writeWords_canRead
  exact caller_region_read s.mem (input s) c.inputRead.valid c.inputRead.read i 1 (by
    change i + 1 ≤ 32
    omega)

theorem entry_replay {base : Addr} {s : CPU} (c : Invocation base s) :
    Replay (imagesAt base) s (observations entryCode s) (entered s) := by
  have pc : s.pc = (imagesAt base).address .main + BitVec.ofNat 64 0 := by
    change s.pc = base + 0#64
    rw [BitVec.add_zero, c.pc]
  have replay := fragment_replay (entry_checked base) pc c.loaded (c.executable .main) (entry_grants c)
  change Replay (imagesAt base) s (observations entryCode s) (execute entryCode s) at replay
  have finish : execute entryCode s = entered s := by
    rw [← entry_bytes]
    exact entered_from_bytes s
  rwa [finish] at replay

end Crypto.Secp256k1.PublicKey.RISCV64
