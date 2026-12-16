import Proofs.KzgFft.X86Compute

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : Cpu}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

def instructionBound (k : Nat) := Joint.throughCost k + 16

theorem local_pair {d : Context} (same : Public c d) (a : Admission c) (b : Admission d) :
    ∃ u v es, c.Path c.entry es u ∧ d.Path d.entry es v ∧ es.length ≤ instructionBound c.req.k ∧
      Result c u ∧ Result d v := by
  let w : Joint := ⟨fun i => if i then d else c,same,a.ready.layout⟩
  have h (i : Bool) : Admission (w.ctx i) := by cases i;exact a;exact b
  obtain ⟨s,es,path,cost,answer⟩ := Joint.computed (w := w) h
  have x : Answer c (s false) := answer false
  have y : Answer d (s true) := answer true
  obtain ⟨eq,le⟩ := exit_public same x y
  have p : c.Path c.entry es (s false) := path false
  have q : d.Path d.entry es (s true) := path true
  refine ⟨_,_,es ++ parentTrace leave (s false),p.append (x.exit_path a.link),?_,?_,
    x.result a.link,y.result b.link⟩
  · rw [eq]
    exact q.append (y.exit_path b.link)
  · rw [List.length_append]
    exact Nat.add_le_add cost le

#print axioms local_pair
end Crypto.Kzg.Fft.X86_64
