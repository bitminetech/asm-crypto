import Proofs.BlsG1Mul.RISCVStandardCaptureReady
import Proofs.BlsG1Mul.RISCVStandardCapturePathExact

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (coordinates pointValue pointRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (execute observations)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open EthLib.Cryptography.Bls (Fp G1)
attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure CaptureInfo (s : CPU) (p : G1 Fp) : Prop where
  path : Replay (imagesAt s) s (observations (span 0 14) s ++ observations enterPointers (execute (span 0 14) s)) (captured s)
  pc : (captured s).pc = s.pc + 50#64
  stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64
  result : (captured s).reg 9#5 = s.reg 12#5
  scalar : (captured s).reg 18#5 = s.reg 11#5
  point : (captured s).reg 20#5 = s.reg 10#5
  literal : (captured s).reg 21#5 = s.pc + BitVec.ofInt 64 Crypto.BlsG1MulProfileImage.riscvInfinityDelta
  original : pointValue (captured s).mem ((captured s).reg 20#5) = coordinates p
  scalarValue : readLimbs (captured s).mem ((captured s).reg 18#5) = readLimbs s.mem (s.reg 11#5)
  valid : (savedArea s).Valid
  separate : (activeStack (captured s)).Disjoint (savedArea s)
  saved : ∀ addr, (savedArea s).Contains addr → (captured s).mem.cells addr =
    (writeWords s.mem (s.reg 2#5-112#64) (fun i => s.reg (frameSlot i).register) 13).cells addr
  reads : ∀ i < 13, (Access.read ((captured s).reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted (captured s).mem = true
  frame : ∀ addr, ¬(savedArea s).Contains addr → (captured s).mem.cells addr = s.mem.cells addr

theorem capture_info (s : CPU) {p : G1 Fp}
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt s) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants ((imagesAt s).bytes .main) ((imagesAt s).address .main) s)
    (stackValid : (entryStack s).Valid)
    (writes : ∀ i < 13, (Access.write (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (reads : ∀ i < 13, (Access.read (s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true)
    (inputValid : (pointRegion (s.reg 10#5)).Valid) (scalarValid : (⟨s.reg 11#5, 32⟩ : Region).Valid)
    (inputAway : (savedArea s).Disjoint (pointRegion (s.reg 10#5))) (scalarAway : (savedArea s).Disjoint (⟨s.reg 11#5, 32⟩ : Region))
    (original : pointValue s.mem (s.reg 10#5) = coordinates p) : CaptureInfo s p := by
  obtain ⟨path,pc,stack,result,scalar,point,literal,memory⟩ := capture_path_exact s loaded executable writes
  have valid := saved_valid s stackValid
  have frame := capture_outside s valid memory
  have pt : pointValue (captured s).mem (s.reg 10#5) = pointValue s.mem (s.reg 10#5) := by
    apply Crypto.BlsG1Add.Standard.RISCV64.point_agrees _ _ _ inputValid
    intro addr hit
    exact frame addr (fun h => inputAway addr ⟨h,hit⟩)
  have sc := Crypto.P256.PointLoad.read_limbs_on scalarValid
    (fun addr hit => frame addr (fun h => scalarAway addr ⟨h,hit⟩)) 0 (by change 0 + 32 ≤ 32; decide)
  have orig : pointValue (captured s).mem ((captured s).reg 20#5) = coordinates p := by rw [point, pt]; exact original
  have sameScalar : readLimbs (captured s).mem ((captured s).reg 18#5) = readLimbs s.mem (s.reg 11#5) := by
    rw [scalar]; simpa using sc
  have readMid (i) (hi : i < 13) :
      (Access.read ((captured s).reg 2#5 + BitVec.ofNat 64 (432 + 8 * i)) .double).permitted (captured s).mem = true := by
    rw [stack]
    have eq : s.reg 2#5 - 544#64 + BitVec.ofNat 64 (432 + 8 * i) =
      s.reg 2#5 - 112#64 + BitVec.ofNat 64 (8 * i) := by rw [BitVec.ofNat_add]; bv_omega
    rw [eq]
    exact path.keeps_access _ (reads i hi)
  exact ⟨path,pc,stack,result,scalar,point,literal,orig,sameScalar,valid,
    saved_disjoint_core s (captured s) stackValid stack,capture_saved s memory,readMid,frame⟩

#print axioms capture_info
end Crypto.BlsG1Mul.Standard.RISCV64
