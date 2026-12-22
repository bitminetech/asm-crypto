import Proofs.Secp256k1Sign.MacOutput
namespace Crypto.Secp256k1.Sign
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)

set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def MacCell (sp p : BitVec 64) : Prop :=
  sp.toNat - 896 ≤ p.toNat ∧ p.toNat < sp.toNat + 424

structure MacLayout (sp stack key message scratch tag : BitVec 64) (link frame : Nat) : Prop where
  available : frame ≤ stack.toNat
  aligned : stack.toNat % 16 = link
  keyAligned : key.toNat % 8 = 0
  messageAligned : message.toNat % 8 = 0
  scratchAligned : scratch.toNat % 8 = 0
  macAligned : tag.toNat % 8 = 0
  keyValid : (⟨key,56⟩ : Region).Valid
  keyRange : ∀ p, (⟨key,56⟩ : Region).Contains p → MacCell sp p
  messageValid : (⟨message,128⟩ : Region).Valid
  messageRange : ∀ p, (⟨message,128⟩ : Region).Contains p → MacCell sp p
  scratchValid : (⟨scratch,200⟩ : Region).Valid
  scratchRange : ∀ p, (⟨scratch,200⟩ : Region).Contains p → MacCell sp p
  macValid : (⟨tag,32⟩ : Region).Valid
  macRange : ∀ p, (⟨tag,32⟩ : Region).Contains p → MacCell sp p
  returnValid : (⟨stack,link⟩ : Region).Valid
  returnRange : ∀ p, (⟨stack,link⟩ : Region).Contains p → MacCell sp p
  stackRange : ∀ p, (stackRegion stack frame).Contains p → MacCell sp p
  stackKey : (stackRegion stack frame).Disjoint (⟨key,56⟩ : Region)
  stackMessage : (stackRegion stack frame).Disjoint (⟨message,128⟩ : Region)
  stackScratch : (stackRegion stack frame).Disjoint (⟨scratch,200⟩ : Region)
  stackMac : (stackRegion stack frame).Disjoint (⟨tag,32⟩ : Region)
  returnMac : (⟨stack,link⟩ : Region).Disjoint (⟨tag,32⟩ : Region)
  returnScratch : (⟨stack,link⟩ : Region).Disjoint (⟨scratch,200⟩ : Region)
  scratchKey : (⟨scratch,200⟩ : Region).Disjoint (⟨key,56⟩ : Region)
  scratchMessage : (⟨scratch,200⟩ : Region).Disjoint (⟨message,128⟩ : Region)
  scratchMac : (⟨scratch,200⟩ : Region).Disjoint (⟨tag,32⟩ : Region)
  macKey : (⟨tag,32⟩ : Region).Disjoint (⟨key,56⟩ : Region)
  macMessage : (⟨tag,32⟩ : Region).Disjoint (⟨message,128⟩ : Region)

theorem mac_layout {sp stack key message scratch tag : BitVec 64} {link frame : Nat}
    (lo : 896 ≤ sp.toNat) (hi : sp.toNat + 424 ≤ 2^64) (aligned : sp.toNat % 16 = 0)
    (width : link = 0 ∨ link = 8) (bound : link + frame ≤ 896)
    (st : stack = sp - BitVec.ofNat 64 link)
    (k : key = sp) (v : message = sp + 64#64)
    (buf : scratch = sp + 192#64) (dst : tag = sp + 392#64) :
    MacLayout sp stack key message scratch tag link frame := by
  have a : stack.toNat = sp.toNat - link := by bv_omega
  have b : (stack - BitVec.ofNat 64 frame).toNat = sp.toNat - link - frame := by bv_omega
  have d : message.toNat = sp.toNat + 64 := by bv_omega
  have e : scratch.toNat = sp.toNat + 192 := by bv_omega
  have f : tag.toNat = sp.toNat + 392 := by bv_omega
  constructor
  all_goals simp only [Region.Valid,Region.Disjoint,Region.Contains,MacCell,stackRegion,
    a,b,k,d,e,f]
  all_goals try intro p
  all_goals omega

end Crypto.Secp256k1.Sign
