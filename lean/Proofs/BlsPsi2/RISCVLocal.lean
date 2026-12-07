import Proofs.BlsPsi2.RISCVContext

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (Op runDecoded DataGrants observations data_grants_append)
open Crypto.P256.ModAdd.RISCV64 (SizedWindows sizedPhaseChecked sized_phase_grants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded fragment_replay checkFragment)
open Crypto.Poly1305.RISCV64 (CodeGrants)

theorem plain_replay {base : Addr} {s : CPU} {off : Nat} {ops : List Op}
    (checked : checkFragment riscvInstructions off ops = true)
    (computed : sizedPhaseChecked 304 [] [] ops = true)
    (pc : s.pc = base+BitVec.ofNat 64 off)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations ops s) (runDecoded ops s) :=
  fragment_replay checked pc code grants (sized_phase_grants ⟨by simp,by simp⟩ computed)

theorem scanned_mask_replay {base : Addr} {s : CPU} (pc : s.pc = base+54#64)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations maskCode s) (runDecoded maskCode s) :=
  plain_replay mask_image (by decide +kernel) pc code grants

def Child.args : Child → List Op
  | .affine => affineArgs
  | .scale => scaleArgs
  | .negate => negArgs

def Child.preparation : Child → Nat
  | .affine => 62
  | .scale => 70
  | .negate => 118

def Child.ready (c : Child) (s : CPU) : CPU :=
  runDecoded c.args s

def Child.entered (c : Child) (s : CPU) : CPU :=
  c.call.step (c.ready s)

theorem child_setup_checked (c : Child) :
    checkFragment riscvInstructions c.preparation (c.args ++ [c.call]) = true := by
  cases c <;> decide +kernel

theorem child_setup_replay {base : Addr} {s : CPU} (c : Child)
    (pc : s.pc = base+BitVec.ofNat 64 c.preparation)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations (c.args ++ [c.call]) s) (c.entered s) := by
  have all := plain_replay (child_setup_checked c)
    (by cases c <;> decide +kernel : sizedPhaseChecked 304 [] [] (c.args ++ [c.call]) = true) pc code grants
  have run : runDecoded (c.args ++ [c.call]) s = c.entered s := by
    rw [Crypto.AES128CTR.RISCV64.run_append]
    rfl
  exact run ▸ all

theorem select_setup_replay {base : Addr} {s : CPU} (y : Bool)
    (pc : s.pc = base+BitVec.ofNat 64 (if y then 128 else 88))
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations (selectArgs y) s) (runDecoded (selectArgs y) s) := by
  have checked : checkFragment riscvInstructions (if y then 128 else 88) (selectArgs y) = true := by
    cases y
    · exact select_args_code.1
    · exact select_args_code.2
  exact plain_replay checked (by cases y <;> decide +kernel) pc code grants

theorem normalize_setup_replay {base : Addr} {s : CPU} (pc : s.pc = base+160#64)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations normalizeArgs s) (runDecoded normalizeArgs s) :=
  plain_replay normalize_args_code (by decide +kernel) pc code grants

theorem zero_setup_replay {base : Addr} {s : CPU} (pc : s.pc = base+192#64)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s) :
    Replay riscvInstructions base s (observations zeroArgs s) (runDecoded zeroArgs s) :=
  plain_replay zero_args_code (by decide +kernel) pc code grants

end Crypto.BlsPsi2.RISCV64
