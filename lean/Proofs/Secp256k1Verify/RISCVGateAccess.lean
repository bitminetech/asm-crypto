import Proofs.Secp256k1Verify.RISCVBoundR
import Proofs.Secp256k1Verify.RISCVBoundS
import Proofs.Secp256k1Verify.RISCVZero
import Proofs.Secp256k1Verify.RISCVVerdict

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Sign.RISCV64 (Readable gate_grants gate check aboveNext lowLt lowSub)
open AES128GHASH.RV64 (LoadRegs load_be_grants)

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


theorem zero_grants (first : Bool) (s : CPU) :
    DataGrants (zeroGate first) s := ⟨rfl,rfl,rfl,rfl,trivial⟩

theorem boundR_grants {s : CPU} (pool : Readable s.mem (s.reg 25)) :
    DataGrants boundR s := by
  have gateOK := gate_grants s (by simpa using pool 0) (pool 1) (pool 2) (pool 3)
  rw [gate,dataGrants_append,Sign.RISCV64.check,dataGrants_append] at gateOK
  rw [boundR,dataGrants_append]
  exact ⟨gateOK.1.1,rfl,trivial⟩

theorem boundS_grants {s : CPU} (h : Readable s.mem (s.pc + 5706#64)) :
    DataGrants boundS s := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp [BitVec.add_assoc] at a b c d
  simp (config := {decide := true}) [boundS,compareHalf,aboveNext,lowLt,lowSub,DataGrants,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,a,b,c,d]

end Crypto.Secp256k1.Verify.RISCV64
