import Proofs.BlsG2Uncompress.X86ParserPair
import Proofs.BlsG2Uncompress.X86ThroughEncoding
import Proofs.BlsG2Uncompress.X86StatusReplay

set_option maxRecDepth 25000
set_option maxHeartbeats 980000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsG2Uncompress.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64 (byteView byteView_write64 byteView_read64)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t : Cpu}


open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (Family)
open Crypto.BlsG1Uncompress.X86_64 (StandardParserEntry ADXParserEntry)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpMul.X86_64 (readLimbs)

def ParserImage : Bool → Type
  | false => Crypto.BlsFpFromBytes.StandardX86_64.Image
  | true => Crypto.BlsFpFromBytes.StandardADXX86_64.Image

def parserFamily : (fast : Bool) → Val → Family (ParserImage fast)
  | false => standardParserFamily
  | true => adxParserFamily

def ParserReady : Bool → Val → Authority → Cpu → Prop
  | false, addr, rights, s => ∃ c : StandardParserEntry addr, c.cpu = s ∧ c.authority = rights
  | true, addr, rights, s => ∃ c : ADXParserEntry addr, c.cpu = s ∧ c.authority = rights

def parserBytes (s : Cpu) : FieldElement := (readLimbs s.mem (s.regs.get .rdi)).bytes

theorem native_limbs (m : Mem) (p : Val) : readLimbs m p = readWords (byteView m) p := by
  simp only [readLimbs, readWords, byteView_read64]
  rfl

structure ParserPublic (a b : Cpu) : Prop where
  stack : a.regs.get .rsp = b.regs.get .rsp
  input : a.regs.get .rdi = b.regs.get .rdi
  output : a.regs.get .rsi = b.regs.get .rsi
  link : a.mem.readSize .q (a.regs.get .rsp) = b.mem.readSize .q (b.regs.get .rsp)
  bytes : parserBytes a = parserBytes b

theorem parser_pair (left : ParserReady fast base ra a) (right : ParserReady fast base rb b)
    (same : ParserPublic a b) :
    ∃ x y ev, LinkedReplay (parserFamily fast base) ra a ev x ∧
      LinkedReplay (parserFamily fast base) rb b ev y ∧ ParserFacts a x (parserBytes a) ∧
      ParserFacts b y (parserBytes b) ∧ ev.length ≤ 10000 := by
  cases fast with
  | false =>
    obtain ⟨c, rfl, rfl⟩ := left
    obtain ⟨d, rfl, rfl⟩ := right
    have ok : Crypto.BlsFpFromBytes.StandardX86_64.SamePublic c.invocation d.invocation := by
      refine ⟨same.stack, same.input, same.output, same.link, ?_⟩
      unfold Crypto.BlsFpFromBytes.StandardX86_64.Invocation.valid
      have bytes : c.invocation.bytes = d.invocation.bytes := same.bytes
      rw [bytes]
    exact paired_standard_caller_parser c d ok
  | true =>
    obtain ⟨c, rfl, rfl⟩ := left
    obtain ⟨d, rfl, rfl⟩ := right
    have ok : Crypto.BlsFpFromBytes.StandardADXX86_64.SamePublic c.invocation d.invocation := by
      refine ⟨same.stack, same.input, same.output, same.link, ?_⟩
      unfold Crypto.BlsFpFromBytes.StandardADXX86_64.Invocation.valid
      have bytes : c.invocation.bytes = d.invocation.bytes := same.bytes
      rw [bytes]
    exact paired_adx_caller_parser c d ok


def parseSite (high : Bool) : StatusSite := if high then .parseHigh else .parseLow

def parserLink (base : Val) (high : Bool) := base + BitVec.ofNat 64 (parseSite high).offset
def parserAddress (fast : Bool) (base : Val) := CallSite.parseHigh.target fast base

structure ParserEntry (fast : Bool) (base : Val) (high : Bool) (origin s : Cpu) : Prop where
  pc : s.rip = parserAddress fast base
  live : s.ms = none
  stack : s.regs.get .rsp = origin.regs.get .rsp - 8#64
  first : s.regs.get .rdi = origin.regs.get .rsp + (if high then 288#64 else 336#64)
  second : s.regs.get .rsi = origin.regs.get .rsp + (if high then 48#64 else 0#64)
  link : s.mem.readSize .q (s.regs.get .rsp) = parserLink base high
  input : s.regs.get .rbx = origin.regs.get .rbx
  output : s.regs.get .rbp = origin.regs.get .rbp
  header : s.regs.get .r12 = origin.regs.get .r12
  bytes : parserBytes s = if high then highBytes (inputBytes origin) else lowBytes (inputBytes origin)

theorem HighEntry.parser (h : HighEntry fast base a s) : ParserEntry fast base true a s :=
  ⟨h.pc, h.live, h.stack, h.first, h.second, h.link, h.input, h.output, h.header,
    by rw [parserBytes, native_limbs]; exact h.high⟩

theorem ParserEntry.public {high : Bool} (x : ParserEntry fast base high a s)
    (y : ParserEntry fast base high b t) (sp : a.regs.get .rsp = b.regs.get .rsp)
    (bytes : inputBytes a = inputBytes b) : ParserPublic s t :=
  ⟨by rw [x.stack, y.stack, sp], by rw [x.first, y.first, sp], by rw [x.second, y.second, sp],
    x.link.trans y.link.symm, by rw [x.bytes, y.bytes, bytes]⟩

#print axioms native_limbs
#print axioms parser_pair
#print axioms HighEntry.parser
#print axioms ParserEntry.public

end Crypto.BlsG2Uncompress.X86_64
