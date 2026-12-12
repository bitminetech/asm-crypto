import Proofs.KzgFrPow.X86ProductFrame
import Proofs.KzgFrPow.X86ReadyProduct
import Proofs.KzgFrPow.X86ControlPath

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.Kzg.FrInverse (encodeValue encoded_canonical)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.Poly1305.X86_64 (CodeAuthority loaded)
open Crypto.Kzg.FrMul (x86ModulusOffset)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted correctionConstants constantWord poolRegion)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

structure RoundResources (base : Val) (auth : Authority) (s : Cpu) (e : ExponentWords) : Prop where
  live : s.ms = none
  memory : RoundMemory base auth s
  code : loaded Wrapper.power.bytes (Wrapper.power.address base) s
  powerExec : CodeAuthority Wrapper.power.bytes (Wrapper.power.address base) auth
  productCode : Crypto.Kzg.FrMul.X86_64.loaded (multiplyAddress base) s
  productExec : CodeAuthority mulInstructions (multiplyAddress base) auth
  expExtent : (⟨s.regs.get .rbp, 32⟩ : Region).Valid
  expRead : ∀ p, (⟨s.regs.get .rbp, 32⟩ : Region).Contains p → canonical p = true ∧ auth.readable p
  expSeparate : (roundStack s).Disjoint ⟨s.regs.get .rbp, 32⟩
  exponent : ExponentLoaded s e

theorem RoundResources.product {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} (res : RoundResources base auth s e)
    (site : ProductSite) (pc : s.rip = base + BitVec.ofNat 64 site.offset) :
    RoundProductReady site base auth s := by
  have target := (res.productExec.code 0 (by decide +kernel)).1
  have canonical : canonical (productBase base) = true := by
    simpa only [multiplyAddress, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using target
  have input : InputsReady site base auth s := ⟨pc, res.live, canonical, res.memory⟩
  exact input.ready res.code res.powerExec res.productCode res.productExec (site.link_canonical res.powerExec)

theorem RoundResources.exp_grant {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} (r : RoundResources base auth s e)
    (i : Fin 256) : DataPermitted auth ⟨false, tableAddress s i.val, 8⟩ := by
  exact region_data auth ⟨s.regs.get .rbp, 32⟩ r.expExtent false r.expRead (8 * (i.val / 64)) 8
    (by change 8 * (i.val / 64) + 8 ≤ 32; have := i.isLt; omega)

theorem RoundResources.branch_target {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu}
    (r : RoundResources base auth s e) (i : Nat) (inside : i < Crypto.Keccak256.byteLength Wrapper.power.bytes) :
    canonical (base + BitVec.ofNat 64 i) = true :=
  (r.powerExec.code i inside).1

theorem RoundProductReady.outside_read {base : Val} {auth : Authority} {site : ProductSite} {s : Cpu}
    (ready : RoundProductReady site base auth s) (valid : (roundStack s).Valid) (target : Region) (extent : target.Valid)
    (separate : (roundStack s).Disjoint target) (off : Nat) (fits : off + 8 ≤ target.bytes) :
    (site.result s).mem.readSize .q (target.base + BitVec.ofNat 64 off) =
      s.mem.readSize .q (target.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have here := caller_region_contains_offset target extent (off + j.val) (by have := j.isLt; omega)
  exact ready.frame_outside valid _ (fun hit => separate _ ⟨hit, here⟩)

attribute [local irreducible] ProductSite.callee ProductSite.result

set_option maxRecDepth 8192 in
theorem RoundResources.after_write {e : ExponentWords} {base : Val} {auth : Authority} {s t : Cpu} {trace}
    (r : RoundResources base auth s e) (path : LinkedReplay base auth s trace t) (live : t.ms = none)
    (sp : t.regs.get .rsp = s.regs.get .rsp) (exp : t.regs.get .rbp = s.regs.get .rbp)
    (frame : ∀ p, ¬(roundStack s).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p)
    (copy : readLimbs t.mem (copyAddress t) = readLimbs s.mem (copyAddress s))
    (acc : (readLimbs t.mem (accumulator t)).value < Crypto.Kzg.FrSub.modulus) :
    RoundResources base auth t e := by
  have stack : roundStack t = roundStack s :=
    congrArg (fun p => (⟨p - 48#64, 144⟩ : Region)) sp
  have outside (target : Region) (extent : target.Valid) (apart : (roundStack s).Disjoint target)
      (off : Nat) (fits : off + 8 ≤ target.bytes) :
      t.mem.readSize .q (target.base + BitVec.ofNat 64 off) = s.mem.readSize .q (target.base + BitVec.ofNat 64 off) := by
    rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have here := caller_region_contains_offset target extent (off + j.val) (by have := j.isLt; omega)
    exact frame _ (fun hit => apart _ ⟨hit, here⟩)
  have other (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord t (multiplyAddress base) off = constantWord s (multiplyAddress base) off := by
    have read := outside _ r.memory.pool r.memory.poolSeparate off fits
    change t.mem.readSize .q ((multiplyAddress base + BitVec.ofNat 64 x86ModulusOffset) + BitVec.ofNat 64 off) = _ at read
    unfold constantWord
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    exact read
  have pool : correctionConstants t (multiplyAddress base) = correctionConstants s (multiplyAddress base) := by
    simp only [correctionConstants, other 0 (by decide), other 8 (by decide), other 16 (by decide), other 24 (by decide)]
  have exponentRegion : (⟨t.regs.get .rbp, 32⟩ : Region) = ⟨s.regs.get .rbp, 32⟩ :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) exp
  refine ⟨live, ?_, path.keeps_code r.powerExec r.code, r.powerExec,
    path.keeps_code r.productExec r.productCode, r.productExec,
    exponentRegion.symm ▸ r.expExtent, exponentRegion.symm ▸ r.expRead, stack.symm ▸ exponentRegion.symm ▸ r.expSeparate, ?_⟩
  · refine ⟨stack.symm ▸ r.memory.span, stack.symm ▸ r.memory.scratchRead, stack.symm ▸ r.memory.scratchWrite,
      r.memory.pool, stack.symm ▸ r.memory.poolSeparate, r.memory.poolRead, ?_, ?_, ?_, ?_⟩
    · rw [pool]
      exact r.memory.modulusMatch
    · exact (other 32 (by decide)).trans r.memory.inverseMatch
    · exact acc
    · rw [copy]
      exact r.memory.copyCanonical
  · intro i
    rw [exp]
    exact (outside _ r.expExtent r.expSeparate (8 * i.val)
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (r.exponent i)

theorem RoundResources.after_product {e : ExponentWords} {base : Val} {auth : Authority} {s : Cpu} {site : ProductSite}
    (r : RoundResources base auth s e) (ready : RoundProductReady site base auth s)
    (acc : (readLimbs (site.result s).mem (accumulator (site.result s))).value < Crypto.Kzg.FrSub.modulus) :
    RoundResources base auth (site.result s) e :=
  r.after_write ready.linked ready.retire_registers.2.alive ready.retire_registers.2.stack
    ready.retire_registers.2.exponent (ready.frame_outside r.memory.span) (ready.copy_held r.memory) acc

theorem RoundResources.after_control {e : ExponentWords} {base : Val} {auth : Authority} {s t : Cpu}
    (r : RoundResources base auth s e) (live : t.ms = none) (same : t.mem = s.mem)
    (stackEq : t.regs.get .rsp = s.regs.get .rsp) (ptrEq : t.regs.get .rbp = s.regs.get .rbp) :
    RoundResources base auth t e := by
  have stack : roundStack t = roundStack s := congrArg (fun p => (⟨p - 48#64, 144⟩ : Region)) stackEq
  have exponent : (⟨t.regs.get .rbp, 32⟩ : Region) = ⟨s.regs.get .rbp, 32⟩ :=
    congrArg (fun p => (⟨p, 32⟩ : Region)) ptrEq
  refine ⟨live, ?_, ?_, r.powerExec, ?_, r.productExec,
    exponent.symm ▸ r.expExtent, exponent.symm ▸ r.expRead, stack.symm ▸ exponent.symm ▸ r.expSeparate, ?_⟩
  · refine ⟨stack.symm ▸ r.memory.span, stack.symm ▸ r.memory.scratchRead, stack.symm ▸ r.memory.scratchWrite,
      r.memory.pool, stack.symm ▸ r.memory.poolSeparate, r.memory.poolRead, ?_, ?_, ?_, ?_⟩
    · unfold correctionConstants constantWord
      rw [same]
      exact r.memory.modulusMatch
    · unfold constantWord
      rw [same]
      exact r.memory.inverseMatch
    · rw [same, show accumulator t = accumulator s from stackEq]
      exact r.memory.accumulatorCanonical
    · rw [same, show copyAddress t = copyAddress s from congrArg (· + 32#64) stackEq]
      exact r.memory.copyCanonical
  · unfold loaded
    rw [same]
    exact r.code
  · unfold Crypto.Kzg.FrMul.X86_64.loaded
    rw [same]
    exact r.productCode
  · intro i
    rw [same, ptrEq]
    exact r.exponent i

end Crypto.Kzg.FrPow.X86_64
