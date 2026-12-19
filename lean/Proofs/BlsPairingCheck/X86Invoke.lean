import Proofs.BlsPairingCheck.X86Replay
import Proofs.BlsPairingCheck.X86Call

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed observations Grants)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.BlsPairingCheck.Image
open Crypto.BlsMillerLoop.X86_64 (entered)

inductive Site where
  | g2 | g1 | miller | conj | mul | final

def Site.offset : Site → Nat
  | .g2 => 747
  | .g1 => 762
  | .miller => 823
  | .conj => 842
  | .mul => 865
  | .final => 938

def Site.beginAt : Site → Nat
  | .g2 => 722
  | .g1 => 752
  | .miller => 799
  | .conj => 828
  | .mul => 847
  | .final => 920

def Site.argBytes : Site → Nat
  | .g2 => 25
  | .g1 => 10
  | .miller => 24
  | .conj => 14
  | .mul => 18
  | .final => 18

def Site.args : Site → List Instr
  | .g2 => g2Args
  | .g1 => g1Args
  | .miller => millerArgs
  | .conj => conjArgs
  | .mul => mulArgs
  | .final => mulArgs


open Crypto.BlsG2Double.X86_64 (hasADX)
variable [FeatureProfile]

def Site.delta : Site → Int
  | .g2 => x86G2AffineDelta
  | .g1 => x86G1AffineDelta
  | .miller => x86MillerDelta
  | .conj => conjDelta hasADX
  | .mul => x86MultiplyDelta
  | .final => x86FinalDelta

def Site.branch (k : Site) := call k.offset k.delta
def Site.child (k : Site) (base : Word) (s : X86.Cpu) :=
  entered base k.offset k.delta (execute k.args s)

omit [FeatureProfile] in
theorem Site.position (k : Site) : k.beginAt + k.argBytes = k.offset := by
  cases k <;> rfl

omit [FeatureProfile] in
theorem Site.pc {s t : X86.Cpu} {base : Word} (k : Site)
    (start : s.rip = base + BitVec.ofNat 64 k.beginAt)
    (prepared : t.rip = s.rip + BitVec.ofNat 64 k.argBytes) :
    t.rip = base + BitVec.ofNat 64 k.offset := by
  rw [prepared,start,BitVec.add_assoc,← BitVec.ofNat_add,k.position]

theorem scale_checked :
    decodeAt 722 = some ⟨.imulr .q .rbx (.reg .r15) (some 576),7⟩ ∧
    722 + 7 ≤ byteLength (bytes hasADX) := by
  cases ‹FeatureProfile› with | mk adx => cases adx <;> decide +kernel

def Site.scalarAt : Site → Nat
  | .g2 => 729
  | k => k.beginAt

def Site.scalarPart : Site → List Instr
  | .g2 => g2Args.tail
  | k => k.args

set_option maxHeartbeats 14000000 in
theorem Site.checked (k : Site) :
    scalarCheck k.scalarAt k.scalarPart = true ∧ decodeAt k.offset = some k.branch ∧
    k.offset < 2^64 ∧ k.offset + 5 ≤ byteLength (bytes hasADX) := by
  cases ‹FeatureProfile› with | mk fast => cases fast <;> cases k <;> decide +kernel

omit [FeatureProfile] in
theorem Site.grants (k : Site) (s : Cpu) (a : Authority) : Grants a k.scalarPart s := by
  cases k <;> simp [Site.scalarPart,Site.args,g1Args,g2Args,millerArgs,conjArgs,mulArgs,Grants,observed,
    Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Crypto.KzgBitReversal.X86_64.move]


theorem Site.front {s start : Cpu} {a : Authority} (k : Site)
    (places : Placed start s a)
    (pc : s.rip = start.rip + BitVec.ofNat 64 k.beginAt)
    (live : (execute k.args s).ms = none) :
    Path start a s (observations k.args s) (execute k.args s) ∧ Placed start (execute k.args s) a := by
  by_cases scale : k = .g2
  · subst k
    let op : Instr := ⟨.imulr .q .rbx (.reg .r15) (some 576),7⟩
    have entry := Crypto.Poly1305.X86_64.execute_live_before Site.g2.args s live
    have first := register_at (i := op) (offset := 722) (data := []) places entry pc (by decide)
      scale_checked.2 scale_checked.1 .scale rfl (by simp)
    have next : Placed start (X86.step op s) a :=
      ⟨fun i => first.keeps_code (places.execute i) (places.image i), places.execute⟩
    have addr : (X86.step op s).rip = start.rip + BitVec.ofNat 64 Site.g2.scalarAt := by
      unfold op
      rw [step_imulr .q .rbx (.reg .r15) (some 576) entry (by decide) rfl]
      change s.rip + 7#64 = _
      rw [pc,BitVec.add_assoc]
      rfl
    have tail := scalar_observations Site.g2.checked.1 addr (Site.g2.grants _ a) live next
    exact ⟨.append (.register first) (.wrapper tail),LinkedReplay.placed tail next⟩
  · have check : scalarCheck k.beginAt k.args = true := by
      have z := k.checked.1
      cases k <;> first | contradiction | exact z
    have rights : Grants a k.args s := by
      have z := k.grants s a
      cases k <;> first | contradiction | exact z
    have path := scalar_observations check pc rights live places
    exact ⟨.wrapper path,LinkedReplay.placed path places⟩

theorem Site.replay {s start : Cpu} {a : Authority} (k : Site)
    (places : Placed start s a)
    (pc : s.rip = start.rip + BitVec.ofNat 64 k.beginAt)
    (pos : (execute k.args s).rip = s.rip + BitVec.ofNat 64 k.argBytes)
    (live : (execute k.args s).ms = none)
    (sp : (execute k.args s).regs.get .rsp = s.regs.get .rsp)
    (safe : canonical (start.rip + BitVec.ofInt 64 k.delta) = true)
    (slot : ∀ j < 8, let q := s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j
                     canonical q = true ∧ a.writable q) :
    Path start a s (observations k.args s ++
      [(start.rip + BitVec.ofNat 64 k.offset,k.branch,[⟨true,s.regs.get .rsp - 8#64,8⟩])])
      (k.child start.rip s) := by
  obtain ⟨_,atSite,fits,bound⟩ := k.checked
  obtain ⟨front,next⟩ := k.front places pc live
  have h := k.pc pc pos
  let t := execute k.args s
  have branch := step_at next live h fits bound atSite
    (.call _ rfl) (show observed t k.branch = some [⟨true,t.regs.get .rsp - 8#64,8⟩] from rfl) (by
      intro ev hit q hq
      obtain rfl := List.mem_singleton.mp hit
      obtain ⟨j,hj,rfl⟩ := hq
      rw [show t.regs.get .rsp = _ from sp]
      exact slot j hj)
  rw [Site.branch,transfer start.rip k.offset k.delta _ h live safe,h,show t.regs.get .rsp = _ from sp] at branch
  exact front.append (.wrapper branch)

#print axioms Site.position
#print axioms Site.pc
#print axioms scale_checked
#print axioms Site.checked
#print axioms Site.grants
#print axioms Site.front
#print axioms Site.replay

end Crypto.BlsPairingCheck.X86_64
