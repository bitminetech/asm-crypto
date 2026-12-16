import Proofs.KzgQuotientInDomain.RISCVBody

set_option autoImplicit false
namespace Crypto.Kzg.QuotientInDomain.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

def tickCode (b : Bool) := if b then advance else next
def tickAt (b : Bool) : Nat := if b then 210 else 90
def tickOut (b : Bool) : Nat := if b then 218 else 98
def tickBack (b : Bool) := startPC (if b then .diff else .sub)
def destination (b : Bool) (i : Nat) := if i + 1 < 4096 then tickBack b else tickOut b

def tickEvents (b : Bool) (s : CPU) := observations (tickCode b) s
def tick (b : Bool) (s : CPU) := execute (tickCode b) s

theorem tick_test (hi : i < 4096) :
    (BitVec.ofNat 64 i + 1#64 < 4096#64) ↔ i + 1 < 4096 := by
  rw [BitVec.lt_def,BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,BitVec.toNat_ofNat]
  omega

theorem tick_public (b : Bool) (pc : s.pc = t.pc) :
    tickEvents b s = tickEvents b t ∧ (tickEvents b s).length ≤ 5 := by
  cases b <;> simp (config := {decide := true}) [tickEvents,tickCode,next_bytes,nextOps,
    advance_bytes,advanceOps,observations,Op.accesses,Op.step,scalar,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,CPU.put,CPU.advance,pc]

theorem tick_path {b : Bool} (h : AtIndex c s i (tickAt b)) :
    c.Path s (tickEvents b s) (tick b s) := by
  have r := h.running.active.ready
  cases b
  · refine embed_main (fragment_replay (fragment _ _ _ fragments.nextOK) h.pc r.main r.exec ?_)
    change Crypto.X25519.Invert.RISCV64.DataGrants next s
    rw [next_bytes]
    exact ⟨rfl,rfl,rfl,trivial⟩
  · refine embed_main (fragment_replay (fragment _ _ _ fragments.advanceOK) h.pc r.main r.exec ?_)
    change Crypto.X25519.Invert.RISCV64.DataGrants advance s
    rw [advance_bytes]
    exact ⟨rfl,rfl,rfl,trivial⟩

end Crypto.Kzg.QuotientInDomain.RISCV64
