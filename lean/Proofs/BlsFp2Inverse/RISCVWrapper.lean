import Proofs.BlsFp2Inverse.RISCVEntry
import Proofs.BlsFp2Inverse.RISCVSail
import Proofs.BlsFp2Inverse.Layout

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded run_append)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice)

set_option maxRecDepth 16000

def layout (s : CPU) : Layout := ⟨s.reg 10, s.reg 11, s.reg 2 - 128#64⟩
def stackBytes : Nat := 1248
def frame (s : CPU) : Region := stackRegion (s.reg 2) stackBytes
def nestedFrame (s : CPU) : Region := regionSlice (frame s) 0 1120
def savedFrame (s : CPU) : Region := regionSlice (frame s) 1216 24

theorem temporary_slice (s : CPU) :
    temporaryArea (layout s) = regionSlice (frame s) 1120 96 := by
  rw [frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem saved_base (s : CPU) : (savedFrame s).base = (layout s).temporary + 96#64 := by
  unfold savedFrame frame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  change s.reg 2 - 32#64 = s.reg 2 - 128#64 + 96#64
  bv_omega

theorem enter_checked : checkFragment riscvInstructions 0 enter = true := by decide +kernel
theorem leave_checked : checkFragment riscvInstructions 86 leave = true := by decide +kernel

theorem setup_checked (site : Site) :
    checkFragment riscvInstructions (setupOffset site) (arguments site ++ [call site]) = true := by
  cases site <;> decide +kernel

theorem args_granted (site : Site) (s : CPU) : DataGrants (arguments site ++ [call site]) s := by
  cases site <;> first | exact ⟨rfl, rfl, rfl, rfl, True.intro⟩ | exact ⟨rfl, rfl, rfl, True.intro⟩

theorem call_path {base : Addr} {s : CPU} (site : Site)
    (loaded : Loaded riscvInstructions base s.mem) (codeGrant : CodeGrants riscvInstructions base s)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    Replay riscvInstructions base s (observations (arguments site ++ [call site]) s) (entered site s) := by
  have run := fragment_replay (setup_checked site) pc loaded codeGrant (args_granted site s)
  change Replay riscvInstructions base s _ (runDecoded (arguments site ++ [call site]) s) at run
  rw [run_append] at run
  exact run

theorem target_pc (site : Site) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    (entered site s).pc = target site base ∧ (entered site s).reg 1 = resume site base := by
  have argPC := (arguments_effect site s).pc
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at argPC
  have offset : setupOffset site + (site.rvOffset - setupOffset site) = site.rvOffset := by
    cases site <;> decide
  rw [offset] at argPC
  unfold entered
  rw [call_effect site _ _ argPC]
  refine ⟨rfl, ?_⟩
  change ((runDecoded (arguments site) s).put 1 (resume site base)).reg 1 = _
  simp

end Crypto.BlsFp2Inverse.RISCV64
