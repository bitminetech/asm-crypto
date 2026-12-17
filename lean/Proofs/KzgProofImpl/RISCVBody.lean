import Proofs.KzgProofImpl.RISCVStep

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.RISCV64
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

variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (List Access)} {z w p acc₁ acc₂ p₂ y₂ : Fr} {ws ps vs ps₂ : List Fr}

structure AtIndex (c : Context) (s : CPU) (i off : Nat) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 off
  indexEq : s.reg 23#5 = BitVec.ofNat 64 i

theorem AtIndex.begin (b : AtIndex c s i (startPC .shift)) :
    Before c s i .shift :=
  ⟨b.running,b.pc,⟨b.running.regs,b.indexEq,fun e => (e rfl).elim⟩⟩

end Crypto.Kzg.ProofImpl.RISCV64
