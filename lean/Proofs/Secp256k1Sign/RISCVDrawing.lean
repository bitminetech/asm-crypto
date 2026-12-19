import Proofs.Secp256k1Sign.RISCVBlocks

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.X25519.Invert.RISCV64 (Op DataGrants dataGrants_append observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Poly1305.RISCV64 (CodeGrants)
open AES128GHASH.RV64 (LoadRegs load_be_grants)

set_option maxRecDepth 26000
set_option maxHeartbeats 2500000

theorem source_grants (src : Source) (s : CPU)
    (canRead : ∀ i < 32, (Access.read (src.address s + BitVec.ofNat 64 i) .byte).permitted s.mem = true) :
    DataGrants (loadInput src) s := by
  have word (t : CPU) (dest : Reg) (off : Nat) (fits : off + 8 ≤ 32)
      (layout : LoadRegs dest src.base 31#5) (ptr : src.address t = src.address s) (memory : t.mem = s.mem) :
      DataGrants (loadLimb src dest off) t := by
    unfold loadLimb
    apply ECDH.RISCV64.load_grants_lift
    apply load_be_grants t dest src.base 31#5 _ layout
    intro i inside
    rw [BitVec.ofNat_add,← BitVec.add_assoc, show t.reg src.base + BitVec.ofNat 64 src.off =
      src.address s from ptr, memory, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact canRead (off + i) (by omega)
  let a := runOps (loadLimb src 17 0) s
  let b := runOps (loadLimb src 16 8) a
  let d := runOps (loadLimb src 15 16) b
  have ra : ReadLimb src 17 0 s a := read_limb src s 17 0 (by cases src <;> constructor <;> decide +kernel)
  have rb : ReadLimb src 16 8 a b := read_limb src a 16 8 (by cases src <;> constructor <;> decide +kernel)
  have rd : ReadLimb src 15 16 b d := read_limb src b 15 16 (by cases src <;> constructor <;> decide +kernel)
  have append (xs ys : List Op) (t : CPU) : runOps (xs ++ ys) t = runOps ys (runOps xs t) := by
    simp only [runOps, List.foldl_append]
  simp only [loadInput, dataGrants_append, append]
  change ((DataGrants (loadLimb src 17 0) s ∧ DataGrants (loadLimb src 16 8) a) ∧
    DataGrants (loadLimb src 15 16) b) ∧ DataGrants (loadLimb src 14 24) d
  exact ⟨⟨⟨word s 17 0 (by decide) (by cases src <;> constructor <;> decide +kernel) rfl rfl,
    word a 16 8 (by decide) (by cases src <;> constructor <;> decide +kernel) ra.source ra.memory⟩,
    word b 15 16 (by decide) (by cases src <;> constructor <;> decide +kernel) (rb.source.trans ra.source) (rb.memory.trans ra.memory)⟩,
    word d 14 24 (by decide) (by cases src <;> constructor <;> decide +kernel) (rd.source.trans (rb.source.trans ra.source))
      (rd.memory.trans (rb.memory.trans ra.memory))⟩


def drawCode := loadInput .nonce ++ nonce

theorem draw_replay {s : CPU} {base : Addr} (pc : s.pc = base + 0x63a#64)
    (code : Loaded (program base) s.mem) (exec : CodeGrants SignImage.RISCV64.instructions base s)
    (v : ∀ i < 32, (Access.read (Source.nonce.address s + BitVec.ofNat 64 i) .byte).permitted s.mem = true)
    (pool : ∀ i : Fin 4, (Access.read (s.reg 25 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true) :
    Replay (program base) s (observations drawCode s) (runOps drawCode s) := by
  have h := block_checked base (off := 0x63a) (by decide +kernel) nonce_input_bytes
  apply fragment_replay h pc code exec
  apply (dataGrants_append _ _ _).mpr
  refine ⟨source_grants .nonce s v,?_⟩
  have input := read_input .nonce s
  apply nonce_grants
  all_goals rw [input.saved _ (by decide) (by decide) (by decide) (by decide) (by decide),input.memory]
  · simpa using pool 0
  · exact pool 1
  · exact pool 2
  · exact pool 3

end Crypto.Secp256k1.Sign.RISCV64
