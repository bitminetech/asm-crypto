import Proofs.BlsMillerLoop.X86Sites

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 12000000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed observations Grants)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.BlsMillerLoop.Image

inductive Site where
  | square | double | addition | doubleLine | addLine

def Site.offset : Site → Nat
  | .square => 1051
  | .double => 1103
  | .addition => 1211
  | .doubleLine => 1122
  | .addLine => 1230

def Site.beginAt : Site → Nat
  | .square => 1044
  | .double => 1086
  | .addition => 1191
  | .doubleLine => 1108
  | .addLine => 1216

def Site.argBytes : Site → Nat
  | .square => 7
  | .double => 17
  | .addition => 20
  | .doubleLine => 14
  | .addLine => 14

def Site.delta : Site → Int
  | .square => x86SquareDelta
  | .double => x86DoubleDelta
  | .addition => x86AddDelta
  | .doubleLine => x86MulLineDelta
  | .addLine => x86MulLineDelta

def Site.args : Site → List Instr
  | .square => squareArgs
  | .double => stepArgs false
  | .addition => stepArgs true
  | .doubleLine => mulArgs
  | .addLine => mulArgs

def Site.branch (k : Site) := call k.offset k.delta
def Site.child (k : Site) (base : Word) (s : X86.Cpu) :=
  entered base k.offset k.delta (execute k.args s)

theorem Site.position (k : Site) : k.beginAt + k.argBytes = k.offset := by
  cases k <;> rfl

theorem Site.pc {s t : X86.Cpu} {base : Word} (k : Site)
    (start : s.rip = base + BitVec.ofNat 64 k.beginAt)
    (prepared : Prepared s t (BitVec.ofNat 64 k.argBytes)) :
    t.rip = base + BitVec.ofNat 64 k.offset := by
  rw [prepared.pc,start,BitVec.add_assoc,← BitVec.ofNat_add,k.position]

theorem Site.checked (k : Site) :
    scalarCheck k.beginAt k.args = true ∧ decodeAt k.offset = some k.branch ∧
    k.offset < 2^64 ∧ k.offset + 5 ≤ byteLength x86Instructions := by
  cases k <;> decide +kernel

theorem Site.grants (k : Site) (s : Cpu) (a : Authority) : Grants a k.args s := by
  cases k <;> simp [Site.args,stepArgs,squareArgs,mulArgs,Grants,observed,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.KzgBitReversal.X86_64.move]

variable [FeatureProfile]

theorem Site.replay {s start : Cpu} {a : Authority} (k : Site)
    (places : Placed start s a)
    (pc : s.rip = start.rip + BitVec.ofNat 64 k.beginAt)
    (p : Prepared s (execute k.args s) (BitVec.ofNat 64 k.argBytes))
    (safe : canonical (start.rip + BitVec.ofInt 64 k.delta) = true)
    (slot : ∀ j < 8, let q := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j
                     canonical q = true ∧ a.writable q) :
    Path start a s (observations k.args s ++
      [(start.rip + BitVec.ofNat 64 k.offset,k.branch,[⟨true,s.regs.get .rsp - 8#64,8⟩])])
      (k.child start.rip s) := by
  obtain ⟨check,atSite,fits,bound⟩ := k.checked
  have front := scalar_observations check pc (k.grants s a) p.live places
  have h := k.pc pc p
  let t := execute k.args s
  have branch := step_at (LinkedReplay.placed front places) p.live h fits bound atSite
    (.call _ rfl) (show observed t k.branch = some [⟨true,t.regs.get .rsp - 8#64,8⟩] from rfl) (by
      intro ev hit q hq
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j,hj,rfl⟩ := hq
      rw [show t.regs.get .rsp = _ from p.stack]
      exact slot j hj)
  rw [Site.branch,call_effect start.rip k.offset k.delta _ h p.live safe,h,show t.regs.get .rsp = _ from p.stack] at branch
  exact .wrapper (front.append branch)

#print axioms Site.position
#print axioms Site.pc
#print axioms Site.checked
#print axioms Site.grants
#print axioms Site.replay

end Crypto.BlsMillerLoop.X86_64
