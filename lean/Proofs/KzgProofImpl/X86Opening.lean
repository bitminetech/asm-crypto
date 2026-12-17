import Proofs.KzgProofImpl.X86EntryTrace
namespace Crypto.Kzg.ProofImpl.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 6800000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}


set_option linter.unusedSimpArgs false
open Crypto.ARM64.Imported (caller_region_write caller_region_contains_offset)
open Crypto.Kzg.BatchInverse.X86_64 (WriteWord)

open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}
variable {j : Session c} {k' : Session d}

structure Initial (j : Session c) (st : TrustedSetup) : Prop where
  ready : Ready c c.entry
  live : Live c.entry
  image : ImageFacts j
  valid : ValidPoint c
  setup : c.req.Setup st (view c.entry)
  mulCode : Frozen c.req (FrMul.X86_64.codeRegion c.mul)
  target : ∀ k, canonical (receiver c.adx c.base k) = true
  resume : ∀ k, canonical (link c.base k) = true


theorem Initial.capture (h : Initial j st)
    (p : c.Path c.entry (entryEvents c.entry) s) (e : Initialized c.entry s) (a : Active c s)
    (outside : Outside c.frame.area (view c.entry) (view s)) : Opening j s (entryEvents c.entry) := by
  have reg : Registers c.entry s := ⟨e.stack,e.settings,e.poly,e.z,e.work,e.proof,e.y⟩
  have keep := (Still.of_stack h.ready.layout outside).stable.shared
  refine ⟨?_,keep,⟨a,reg,e.live,h.mulCode,h.target,h.resume⟩,e,e.pc⟩
  exact (Progress.start j).append p (.stack outside)

theorem Initial.opened (h : Initial j st) : Opening j (captured c.entry) (entryEvents c.entry) := by
  obtain ⟨p,e,a,o⟩ := h.ready.reserve h.live
  exact h.capture p e a o

theorem from_entry (same : Public c d) (a : Initial j st) (b : Initial k' st') (eq : point c = point d) :
    ∃ u v fs, Progress j fs u ∧ Progress k' fs v ∧
      CombinedArgs c st (view c.entry) u ∧ CombinedArgs d st' (view d.entry) v ∧
      fs.length ≤ ((28 + evalCost c) + domainCost c) + loopCost (nativeLoop j k') c := by
  obtain ⟨e,n⟩ := entry_public same a.ready b.ready a.live b.live
  have g := b.opened
  rw [← e] at g
  obtain ⟨u,v,fs,x,y,h,k,m⟩ := through_loops same a.opened g a.image b.image a.valid b.valid eq a.setup b.setup
  exact ⟨u,v,fs,x,y,h,k,m.trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add n (Nat.le_refl _))
    (Nat.le_refl _)) (Nat.le_refl _))⟩

#print axioms from_entry

end Crypto.Kzg.ProofImpl.X86_64
