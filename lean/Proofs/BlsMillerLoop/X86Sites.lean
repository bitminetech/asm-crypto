import Proofs.BlsMillerLoop.X86CopyReplay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

def copySite (sq add : Bool) : Nat := if sq then 1056 else if add then 1235 else 1127
def copyEnd (sq add : Bool) : Nat := if sq then 1079 else if add then 1261 else 1153

open X86 Crypto.Baseline
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsMillerLoop.Image (x86Instructions)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

theorem copy_checks (sq add : Bool) :
    let site := copySite sq add
    scalarCheck site [clear] = true ∧ scalarCheck (site+2) (copyBody sq) = true ∧
    decodeAt (site+copyOffset sq) = some (copyJump sq) ∧ site+copyOffset sq < 2^64 ∧
    site+copyOffset sq+2 ≤ byteLength x86Instructions ∧ site+2 < byteLength x86Instructions := by
  cases sq <;> cases add <;> decide +kernel

attribute [local irreducible] moving

theorem transfer [FeatureProfile] {start s : Cpu} {b : Buffers} {auth : Authority} (sq add : Bool)
    (v : b.Valid) (a : Pointers b s) (live : s.ms = none)
    (placed : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 (copySite sq add))
    (read : ∀ p, b.scratch.Contains p → canonical p = true ∧ auth.readable p)
    (write : ∀ p, b.output.Contains p → canonical p = true ∧ auth.writable p) :
    let t := moving sq s 72
    Path start auth s (transferTrace b sq s.rip 72) t ∧ CopyBack b (b.src sq) (memory s) (memory t) ∧
      Carried s t ∧ t.regs.get .rsp = s.regs.get .rsp ∧ t.ms = none ∧
      t.rip = start.rip + BitVec.ofNat 64 (copyEnd sq add) := by
  obtain ⟨p,q,r,fits,inside,hit⟩ := copy_checks sq add
  have safe : canonical (s.rip + 2#64) = true := by
    rw [pc,BitVec.add_assoc]
    rw [← common_bytes Crypto.BlsG2Double.X86_64.hasADX] at hit
    have rights := ((placed.execute .wrapper).code (copySite sq add + 2) hit).1
    rw [BitVec.ofNat_add] at rights
    exact rights
  have path := transfer_replay sq v a live placed pc safe p q r fits inside read write 72 (by decide)
  obtain ⟨effect,regs,sp,status,next⟩ := copied v a sq live safe
  refine ⟨.wrapper path,effect,regs,sp,status,?_⟩
  rw [next,pc,BitVec.add_assoc]
  cases sq <;> cases add <;> rfl

#print axioms copy_checks
#print axioms transfer

end Crypto.BlsMillerLoop.X86_64
