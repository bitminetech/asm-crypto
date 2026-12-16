import Proofs.KzgFft.RISCVJoint

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations DataGrants scalar)
set_option linter.unusedSimpArgs false

inductive Edge where
  | start
  | stageGuard
  | reset
  | pairNext
  | stageNext
  | inverseGuard
  | scaleStart
  | scaleNext

namespace Edge

def code : Edge → List Op
  | .start => Crypto.Kzg.Fft.RISCV64.start
  | .stageGuard => Crypto.Kzg.Fft.RISCV64.stageGuard
  | .reset => Crypto.Kzg.Fft.RISCV64.reset
  | .pairNext => Crypto.Kzg.Fft.RISCV64.pairNext
  | .stageNext => Crypto.Kzg.Fft.RISCV64.stageNext
  | .inverseGuard => Crypto.Kzg.Fft.RISCV64.inverseGuard
  | .scaleStart => Crypto.Kzg.Fft.RISCV64.scaleStart
  | .scaleNext => Crypto.Kzg.Fft.RISCV64.scaleNext

def entry : Edge → Nat
  | .start => 52
  | .stageGuard => 58
  | .reset => 62
  | .pairNext => 200
  | .stageNext => 210
  | .inverseGuard => 218
  | .scaleStart => 254
  | .scaleNext => 300

def result (e : Edge) (s : CPU) := runCode e.code s
def trace (e : Edge) (s : CPU) := observations e.code s
variable {c : Context} {s t : CPU}

theorem checked (e : Edge) : Linked.checkFragment referenceImages () e.entry e.code = true := by
  cases e with
  | start => exact fragments.startOK
  | stageGuard => exact fragments.stageGuardOK
  | reset => exact fragments.resetOK
  | pairNext => exact fragments.pairNextOK
  | stageNext => exact fragments.stageNextOK
  | inverseGuard => exact fragments.inverseGuardOK
  | scaleStart => exact fragments.scaleStartOK
  | scaleNext => exact fragments.scaleNextOK

theorem grants (s : CPU) (e : Edge) : DataGrants e.code s := by
  cases e with
  | start => rw [code,start_bytes];exact ⟨rfl,rfl,trivial⟩
  | stageGuard => rw [code,stageGuard_bytes];exact ⟨rfl,trivial⟩
  | reset => rw [code,reset_bytes];exact ⟨rfl,trivial⟩
  | pairNext => rw [code,pairNext_bytes];exact ⟨rfl,rfl,rfl,trivial⟩
  | stageNext => rw [code,stageNext_bytes];exact ⟨rfl,rfl,rfl,trivial⟩
  | inverseGuard => rw [code,inverseGuard_bytes];exact ⟨rfl,trivial⟩
  | scaleStart => rw [code,scaleStart_bytes];exact ⟨rfl,trivial⟩
  | scaleNext => rw [code,scaleNext_bytes];exact ⟨rfl,rfl,trivial⟩

theorem path (e : Edge) (h : Running c s)
    (pc : s.pc = c.base + BitVec.ofNat 64 e.entry) :
    c.Path s (e.trace s) (e.result s) := by
  have r := h.active.ready
  exact Linked.fragment_replay (main_checked c.base e.checked) pc r.code r.exec (grants s e)

theorem equal_trace (e : Edge) (pc : s.pc = t.pc) :
    e.trace s = e.trace t ∧ (e.trace s).length ≤ 8 := by
  cases e <;> simp (config := {decide := true}) [trace,code,
    start_bytes,startOps,
    stageGuard_bytes,stageGuardOps,
    reset_bytes,resetOps,
    pairNext_bytes,pairNextOps,
    stageNext_bytes,stageNextOps,
    inverseGuard_bytes,inverseGuardOps,
    scaleStart_bytes,scaleStartOps,
    scaleNext_bytes,scaleNextOps,
    observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,Crypto.X25519.Invert.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]
  all_goals repeat first | rfl | constructor

end Edge
end Crypto.Kzg.Fft.RISCV64
