import Proofs.BlsMillerLoop.X86Replay

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsMillerLoop.Image (x86Instructions)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear observed observations Grants)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

def copyOffset (sq : Bool) := if sq then 21 else 24

def transferTrace (b : Buffers) (sq : Bool) (pc : Word) : Nat → List Event
  | 0 => [(pc,clear,[])]
  | i+1 => transferTrace b sq pc i ++
    (indexedTrace sq (pc + 2#64) (b.src sq) b.f (BitVec.ofNat 64 (8 * i)) ++
      [(pc + BitVec.ofNat 64 (copyOffset sq),copyJump sq,[])])

theorem transfer_length (b : Buffers) (sq : Bool) (pc : Word) (n : Nat) :
    (transferTrace b sq pc n).length = 1 + n*5 := by
  induction n with
  | zero => rfl
  | succ i ih =>
    rw [transferTrace,List.length_append,ih,Nat.succ_mul i 5,← Nat.add_assoc]
    rfl

attribute [local irreducible] moving
variable [FeatureProfile]

theorem transfer_replay {start s : Cpu} {b : Buffers} {site : Nat} {auth : Authority}
    (sq : Bool) (v : b.Valid) (a : Pointers b s) (live : s.ms = none)
    (placed : Placed start s auth) (pc : s.rip = start.rip + BitVec.ofNat 64 site)
    (safe : canonical (s.rip + 2#64) = true)
    (check : scalarCheck site [clear] = true)
    (body : scalarCheck (site+2) (copyBody sq) = true)
    (jump : decodeAt (site+copyOffset sq) = some (copyJump sq))
    (small : site+copyOffset sq < 2^64)
    (inside : site+copyOffset sq+2 ≤ byteLength x86Instructions)
    (read : ∀ p, b.scratch.Contains p → canonical p = true ∧ auth.readable p)
    (write : ∀ p, b.output.Contains p → canonical p = true ∧ auth.writable p)
    (n : Nat) (bound : n ≤ 72) :
    LinkedReplay (wrapper start.rip) auth s (transferTrace b sq s.rip n) (moving sq s n) := by
  induction n with
  | zero =>
    have grant : Grants auth [clear] s := ⟨⟨[],rfl,by simp⟩,trivial⟩
    rw [moving_zero]
    exact scalar_observations check pc grant (set_copy s live).2.2.2.2.1 placed
  | succ i ih =>
    have hi : i < 72 := by omega
    have earlier := ih (by omega)
    let u := moving sq s i
    have h : Progress b sq s u i := progress v a sq live safe i (by omega)
    have pos : u.rip = s.rip + 2#64 := by rw [h.pc,if_neg (by omega)]
    have atPC : u.rip = start.rip + BitVec.ofNat 64 (site+2) := by
      rw [pos,pc,BitVec.add_assoc,BitVec.ofNat_add]
    have ptr : Pointers b u := ⟨h.kept.rbx.trans a.acc,h.kept.r13.trans a.work⟩
    have grants := body_grants u sq auth h.live (by
      intro j hj
      dsimp only
      rw [origin_eq ptr,h.index,BitVec.add_assoc,← BitVec.ofNat_add]
      exact read _ ((v.src sq).2 _ (Crypto.ARM64.Imported.caller_region_contains_offset _
        (v.src sq).1 _ (by change 8 * i + j < 576;omega)))) (by
      intro j hj
      dsimp only
      rw [ptr.acc,h.index,BitVec.add_assoc,← BitVec.ofNat_add]
      exact write _ (Crypto.ARM64.Imported.caller_region_contains_offset _ v.output _
        (by change 8 * i + j < 576;omega)))
    let t := execute (copyBody sq) u
    have ready : Placed start u auth := LinkedReplay.placed earlier placed
    obtain ⟨_,next,ok,_⟩ := body_effect u sq h.live
    have front := scalar_observations body atPC grants ok ready
    rw [body_seen _ _ h.live,pos,origin_eq ptr,ptr.acc,h.index] at front
    have link : t.rip = s.rip + BitVec.ofNat 64 (copyOffset sq) := by
      rw [next,pos,BitVec.add_assoc];cases sq <;> rfl
    have jumpPC : t.rip = start.rip + BitVec.ofNat 64 (site+copyOffset sq) := by
      rw [link,pc,BitVec.add_assoc,BitVec.ofNat_add]
    have back := step_at (LinkedReplay.placed front ready) ok jumpPC small inside jump
      (.branch .ne (if sq then -21#64 else -24#64) 2 rfl)
      (show observed t (copyJump sq) = some [] from rfl) (by simp)
    rw [link] at back
    rw [moving_succ,transferTrace]
    exact earlier.append (front.append back)

#print axioms transfer_length
#print axioms transfer_replay

end Crypto.BlsMillerLoop.X86_64
