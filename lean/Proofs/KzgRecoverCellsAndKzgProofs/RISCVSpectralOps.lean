import Proofs.KzgRecoverCellsAndKzgProofs.RISCVDuplicatePlan
import Proofs.KzgRecoverCellsAndKzgProofs.Transforms
set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 48000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral

open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Blocks (Context Installed Path lower)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (ins li br mov add lift)

open Transforms (Step)

def call : Step → CellRoutine.Call
  | .forward => ⟨784,"crypto_kzg_fft",-22272⟩
  | .numerator => ⟨886,"crypto_kzg_fft",-22272⟩
  | .shift => ⟨910,"crypto_kzg_coset_fft",-21728⟩
  | .denominator => ⟨958,"crypto_kzg_coset_fft",-21728⟩
  | .restore => ⟨1084,"crypto_kzg_coset_fft",-21728⟩

def offset : Step → Nat
  | .forward => 758
  | .numerator => 866
  | .shift => 890
  | .denominator => 938
  | .restore => 1064

def code : Step → List Op
  | .forward => [mov 10 24,ins (.auipc 11 0),add 11 11 640,
    lift (.lui 19 524288),ins (.add 19 19 20) 2,mov 12 19,ins (.auipc 13 (-24576#64)),add 13 13 1480]
  | .numerator => [mov 10 26,ins (.auipc 11 0),add 11 11 532,
    mov 12 19,ins (.auipc 13 (-24576#64)),add 13 13 1386]
  | .shift => [mov 10 26,ins (.auipc 11 0),add 11 11 508,
    mov 12 19,ins (.auipc 13 (-24576#64)),add 13 13 1354]
  | .denominator => [mov 10 24,ins (.auipc 11 0),add 11 11 460,
    mov 12 19,ins (.auipc 13 (-24576#64)),add 13 13 1306]
  | .restore => [mov 10 26,ins (.auipc 11 0),add 11 11 334,
    mov 12 19,ins (.auipc 13 (-24576#64)),add 13 13 1188]

def checked (b : Step) :=
  Placed.checkFragment .recover (offset b) ((code b).map lower)

theorem linked (b : Step) : checked b = true := by
  cases b <;> decide +kernel

theorem member (b : Step) : call b ∈ Calls.calls .recover := by
  cases b <;> decide +kernel

def Grants (_c : Context) (b : Step) (s : CPU) :=
  Crypto.AES128CTR.RISCV64.DataGrants ((code b).map lower) s

theorem replay {c : Context} (b : Step) (s : CPU)
    (pc : s.pc = c.base + BitVec.ofNat 64 (offset b))
    (image : Installed c s) (grants : Grants c b s) :
    Path c s (observations (code b) s) (execute (code b) s) := by
  have path := Placed.fragment_replay (off := offset b) (ops := (code b).map lower)
    (linked b) pc image.1 image.2 grants
  rwa [Blocks.log,Crypto.AES128CTR.RISCV64.run_core] at path

#print axioms linked
#print axioms member
#print axioms replay
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Spectral
