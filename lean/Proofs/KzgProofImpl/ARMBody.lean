import Proofs.KzgProofImpl.ARMStep

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (InstructionObservation)} {z w p acc₁ acc₂ p₂ y₂ : Fr} {ws ps vs ps₂ : List Fr}

structure AtIndex (c : Context) (s : State) (i off : Nat) : Prop where
  running : Running c s
  pc : s.pc = c.base + BitVec.ofNat 64 off
  indexEq : s.readReg64 .x25 = BitVec.ofNat 64 i

theorem AtIndex.begin (b : AtIndex c s i (startPC .shift)) :
    Before c s i .shift :=
  ⟨b.running,b.pc,⟨b.running.regs,b.indexEq,by intro e; cases e⟩⟩

end Crypto.Kzg.ProofImpl.ARM64
