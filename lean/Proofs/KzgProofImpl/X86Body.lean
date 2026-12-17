import Proofs.KzgProofImpl.X86Step

set_option autoImplicit false
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}
variable {es : List (Event)} {z w p acc₁ acc₂ p₂ y₂ : Fr} {ws ps vs ps₂ : List Fr}

structure AtIndex (c : Context) (s : Cpu) (i off : Nat) : Prop where
  running : Running c s
  pc : s.rip = c.base + BitVec.ofNat 64 off
  indexEq : index s = BitVec.ofNat 64 i

theorem AtIndex.begin (b : AtIndex c s i (startPC .shift)) :
    Before c s i .shift :=
  ⟨b.running,b.pc,⟨b.running.regs,b.indexEq,trivial⟩⟩

end Crypto.Kzg.ProofImpl.X86_64
