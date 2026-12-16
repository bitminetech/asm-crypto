import Proofs.KzgFft.ARMCompute

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

def instructionBound (k : Nat) := Joint.throughCost k + 16

theorem local_pair {d : Context} (same : Public c d) (a : Admission c) (b : Admission d)
    (link : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
    ∃ u v es, c.Path c.entry es u ∧ d.Path d.entry es v ∧ es.length ≤ instructionBound c.req.k ∧
      Result c u ∧ Result d v := by
  let w : Joint := ⟨fun i => if i then d else c,same,a.ready.layout⟩
  have h (i : Bool) : Admission (w.ctx i) := by cases i;exact a;exact b
  obtain ⟨s,es,path,cost,answer⟩ := Joint.computed (w := w) h
  have x : Answer c (s false) := answer false
  have y : Answer d (s true) := answer true
  obtain ⟨eq,le⟩ := exit_public same x y a.link b.link link
  have p : c.Path c.entry es (s false) := path false
  have q : d.Path d.entry es (s true) := path true
  refine ⟨_,_,es ++ decodedEvents leave (s false),p.append (x.exit_path a.link),?_,?_,
    x.result a.link,y.result b.link⟩
  · rw [eq]
    exact q.append (y.exit_path b.link)
  · rw [List.length_append]
    exact Nat.add_le_add cost le

#print axioms local_pair
end Crypto.Kzg.Fft.ARM64
