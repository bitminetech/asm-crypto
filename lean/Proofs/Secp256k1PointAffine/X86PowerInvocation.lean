import Proofs.Secp256k1PointAffine.X86Power

namespace Crypto.Secp256k1.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (child_scoped)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModPow (encodeMont)
open Crypto.Secp256k1.ModPow.X86_64 (scopeAt Readable Writable initialModulus initialBase initialInverse initialOne
  stack returnSlot destination input exponentInput constants codeRegion childCodeRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

abbrev powerBytes := Crypto.Secp256k1.ModPow.X86_64.instructions
abbrev multiplyBytes := Crypto.Ed25519.ScalarMulImage.X86_64.instructions

def childBase (base : Val) : Val :=
  powerBase base + BitVec.ofNat 64 Crypto.Secp256k1.ModPow.X86_64.multiplierOffset

structure PowerReady (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  pc : cpu.rip = powerBase base
  live : cpu.ms = none
  code : loaded powerBytes (powerBase base) cpu
  child : loaded multiplyBytes (childBase base) cpu
  codeValid : (codeRegion (powerBase base)).Valid
  childValid : (childCodeRegion (powerBase base)).Valid
  codeAccess : CodeAuthority powerBytes (powerBase base) authority
  childAccess : CodeAuthority multiplyBytes (childBase base) authority
  available : 208 ≤ (cpu.regs.get .rsp).toNat
  stackAlignment : (cpu.regs.get .rsp).toNat % 16 = 8
  source : Readable (input cpu) authority
  exponent : Readable (exponentInput cpu) authority
  config : Readable (constants cpu) authority
  result : Writable (destination cpu) authority
  link : Readable (returnSlot cpu) authority
  frameRead : ∀ p, (stack cpu).Contains p → canonical p = true ∧ authority.readable p
  frameWrite : ∀ p, (stack cpu).Contains p → canonical p = true ∧ authority.writable p
  frameInput : (stack cpu).Disjoint (input cpu)
  frameExponent : (stack cpu).Disjoint (exponentInput cpu)
  frameTable : (stack cpu).Disjoint (constants cpu)
  frameResult : (stack cpu).Disjoint (destination cpu)
  frameLink : (stack cpu).Disjoint (returnSlot cpu)
  resultInput : (destination cpu).Disjoint (input cpu)
  resultExp : (destination cpu).Disjoint (exponentInput cpu)
  resultTable : (destination cpu).Disjoint (constants cpu)
  resultLink : (destination cpu).Disjoint (returnSlot cpu)
  returnCanonical : canonical (cpu.mem.readSize .q (returnSlot cpu).base) = true
  modulo : Modulus (initialModulus cpu) (initialInverse cpu)
  reduced : initialBase cpu < initialModulus cpu
  one : initialOne cpu = encodeMont (initialModulus cpu) 1

private theorem operand_read {base : Val} {s : Cpu} {p : Val}
    (h : (input s).Contains p ∨ (exponentInput s).Contains p ∨ (constants s).Contains p) :
    (scopeAt (powerBase base) s).protected p := by
  exact .inl (.inr (.inr (.inr h)))

def PowerReady.invocation {base : Val} {s : Cpu} {a : Authority} (h : PowerReady base s a) :
    Crypto.Secp256k1.ModPow.X86_64.Invocation (powerBase base) where
  cpu := s
  authority := powerAuthority base s a
  pc := h.pc
  live := h.live
  code := h.code
  child := h.child
  codeValid := h.codeValid
  childValid := h.childValid
  codeAccess := ⟨fun j inside => by
    obtain ⟨canonical, fetch⟩ := h.codeAccess.code j inside
    exact ⟨canonical, fetch, .inl (.inl (caller_region_contains_offset _ h.codeValid j inside))⟩,
    fun p ex wr => h.codeAccess.separate p ex.1 wr.1⟩
  childAccess := ⟨fun j inside => by
    obtain ⟨canonical, fetch⟩ := h.childAccess.code j inside
    exact ⟨canonical, fetch, .inl (.inr (.inl (caller_region_contains_offset _ h.childValid j inside)))⟩,
    fun p ex wr => h.childAccess.separate p ex.1 wr.1⟩
  available := h.available
  stackAlignment := h.stackAlignment
  source := ⟨h.source.extent, fun p hit => ⟨(h.source.read p hit).1, (h.source.read p hit).2, operand_read (.inl hit)⟩⟩
  exponent := ⟨h.exponent.extent, fun p hit => ⟨(h.exponent.read p hit).1, (h.exponent.read p hit).2,
    operand_read (.inr (.inl hit))⟩⟩
  config := ⟨h.config.extent, fun p hit => ⟨(h.config.read p hit).1, (h.config.read p hit).2,
    operand_read (.inr (.inr hit))⟩⟩
  result := ⟨h.result.extent, fun p hit => ⟨(h.result.write p hit).1, (h.result.write p hit).2, .inr hit⟩⟩
  link := ⟨h.link.extent, fun p hit => ⟨(h.link.read p hit).1, (h.link.read p hit).2, .inl (.inr (.inr (.inl hit)))⟩⟩
  frameRead := fun p hit => ⟨(h.frameRead p hit).1, (h.frameRead p hit).2, .inr (.inl hit)⟩
  frameWrite := fun p hit => ⟨(h.frameWrite p hit).1, (h.frameWrite p hit).2, .inl hit⟩
  frameInput := h.frameInput
  frameExponent := h.frameExponent
  frameTable := h.frameTable
  frameResult := h.frameResult
  frameLink := h.frameLink
  resultInput := h.resultInput
  resultExp := h.resultExp
  resultTable := h.resultTable
  resultLink := h.resultLink
  permissions := child_scoped _ _
  returnCanonical := h.returnCanonical
  modulo := h.modulo
  reduced := h.reduced
  one := h.one

end Crypto.Secp256k1.PointAffine.X86_64
