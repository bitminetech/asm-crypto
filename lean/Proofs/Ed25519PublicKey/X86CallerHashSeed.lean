import Proofs.Ed25519PublicKey.X86CallerScope
import Proofs.Ed25519PublicKey.X86ExpandHashEntryData
import Proofs.Ed25519PublicKey.X86CallerExpandPrefix

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Ed25519.PublicKey (CallerGeometry stackAllocation seedRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct)

private theorem rootStackBase (windows : Bool) (s : Cpu) :
    (stackAllocation (x86Profile windows) (s.regs.get .rsp)).base = s.regs.get .rsp - 1416#64 := by
  cases windows <;> rfl

private theorem seedStackGap {windows base} {s : Cpu}
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (j : Fin 32) (address : Val) (offset width : Nat) (fits : offset + width ≤ 1416)
    (position : address = (s.regs.get .rsp - 1416#64) + BitVec.ofNat 64 offset) :
    width ≤ (s.regs.get .rdi + BitVec.ofNat 64 j.val - address).toNat := by
  let p := s.regs.get .rdi + BitVec.ofNat 64 j.val
  let delta := (p - address).toNat
  have input := caller_region_contains_offset _ geometry.seedValid j.val j.isLt
  have length : (stackAllocation (x86Profile windows) (s.regs.get .rsp)).bytes = 1416 := by
    cases windows <;> rfl
  by_contra! close
  have inside : offset + delta < (stackAllocation (x86Profile windows) (s.regs.get .rsp)).bytes := by
    change delta < width at close
    rw [length]
    omega
  have address' : (stackAllocation (x86Profile windows) (s.regs.get .rsp)).base +
      BitVec.ofNat 64 (offset + delta) = p := by
    rw [rootStackBase, BitVec.ofNat_add, ← BitVec.add_assoc, ← position]
    exact address_reconstruct address p
  have here := caller_region_contains_offset _ geometry.stackValid _ inside
  rw [address'] at here
  exact geometry.stackSeed p ⟨here, input⟩

private theorem descriptorBase (s : Cpu) (entry : PublicExpandEntryView base s) :
    (publicExpandEntry s).regs.get .rsp - 120#64 = (s.regs.get .rsp - 1416#64) + 1040#64 := by
  rw [entry.stack, BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem expandSavedBase (s : Cpu) (entry : PublicExpandEntryView base s) :
    savedBase (publicExpandEntry s) = (s.regs.get .rsp - 1416#64) + 1112#64 := by
  rw [savedBase, entry.stack, BitVec.sub_sub]
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem publicExpand_seedSnapshot {windows base auth s}
    (entry : CallerExpandMemory windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi)) :
    ExpandSeedSnapshot (publicExpandEntry s) := by
  have state := publicKeyExpandEntry_fromMemory entry.top
  refine ⟨⟨state.live, fun j => ?_⟩, fun j => ?_⟩
  · rw [state.seed]
    exact seedStackGap geometry j _ 1040 56 (by decide) (descriptorBase s state)
  · rw [state.seed]
    exact seedStackGap geometry j _ 1112 48 (by decide) (expandSavedBase s state)

structure CallerHashSeed (windows : Bool) (s : Cpu) (seed : Vector UInt8 32) : Prop where
  data : ExpandHashEntryData windows (publicExpandEntry s)
  bytes : ∀ j : Fin 32, let h := expandSHAEntry windows (publicExpandEntry s)
    h.mem.read (h.regs.get .rdi + 24#64 + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec

set_option maxRecDepth 8192 in
theorem publicKeyHash_seedFromCaller {windows base auth s seed} (entry : CallerExpandMemory windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (bytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec) :
    CallerHashSeed windows s seed := by
  have setup := publicKeyExpandPrefix_placement entry
  have data := expandHashEntry_data setup (publicExpand_seedSnapshot entry geometry)
  refine ⟨data, ?_⟩
  intro j
  have state := publicKeyExpandEntry_fromMemory entry.top
  obtain ⟨_, path⟩ := publicKeyLinkedEntry_fromMemory (windows := windows) entry.top
  let p := s.regs.get .rdi + BitVec.ofNat 64 j.val
  have read : (publicExpandEntry s).mem.read p = s.mem.read p := by
    have held : (publicKeyScope windows base s).shared p :=
      Or.inr (Or.inr (Or.inl (caller_region_contains_offset _ geometry.seedValid j.val j.isLt)))
    exact path.frame p (fun e present op =>
      geometry.separates p held ((path.borrowed rights e present).2.1 p op))
  have source := data.seed j
  rw [state.seed] at source
  exact source.trans (read.trans (bytes j))

end Crypto.Ed25519.PublicKey.X86_64
