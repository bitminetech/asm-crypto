import Proofs.KzgProofImpl.ARMEntryTrace
namespace Crypto.Kzg.ProofImpl.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}

structure Initial (c : Context) (st : TrustedSetup) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  image : ImageFacts c
  valid : ValidPoint c
  setup : c.req.Setup st (view c.entry)
  mulCode : Frozen c.req (FrMul.ARM64.programRegion c.mul)


theorem Initial.capture (h : Initial c st)
    (p : c.Path c.entry (entryEvents c.entry) s) (e : Initialized c.entry s) (a : Active c s)
    (outside : Outside c.frame.area (view c.entry) (view s)) : Opening c s (entryEvents c.entry) := by
  have reg : Registers c.entry s := ⟨e.stack,e.settings,e.poly,e.z,e.work,e.proof,e.y⟩
  have keep := (Still.of_stack h.ready.layout outside).stable.shared
  refine ⟨?_,keep,⟨a,reg,e.live.trans h.live,h.mulCode⟩,e,e.pc⟩
  exact ⟨p,.stack outside⟩

theorem Initial.opened (h : Initial c st) : Opening c (captured c.entry) (entryEvents c.entry) := by
  obtain ⟨p,e,a,o⟩ := h.ready.reserve h.live
  exact h.capture p e a o

theorem from_entry (same : Public c d) (a : Initial c st) (b : Initial d st') (eq : point c = point d) :
    ∃ u v fs, PrefixPath c u fs ∧ PrefixPath d v fs ∧
      CombinedArgs c st (view c.entry) u ∧ CombinedArgs d st' (view d.entry) v ∧
      fs.length ≤ ((28 + evalCost c) + domainCost) + loopCost (nativeLoop c) c := by
  obtain ⟨e,n⟩ := entry_public same a.ready b.ready a.live b.live
  have g := b.opened
  rw [← e] at g
  obtain ⟨u,v,fs,x,y,h,k,m⟩ := through_loops same a.opened g a.image b.image a.valid b.valid eq a.setup b.setup
  exact ⟨u,v,fs,x,y,h,k,m.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n (Nat.le_refl _))
    (Nat.le_refl _)) (Nat.le_refl _))⟩

#print axioms from_entry

end Crypto.Kzg.ProofImpl.ARM64
