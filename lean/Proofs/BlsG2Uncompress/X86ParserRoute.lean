import Proofs.BlsG2Uncompress.X86ParserRoom

set_option maxRecDepth 25000
set_option maxHeartbeats 540000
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
open Crypto.BlsFpNeg (FieldElement modulusWords)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpCanonical.X86_64 (stack wideStack)

variable {high : Bool} {u v : Cpu} {ev : List Event}


inductive ParsingPath (fast : Bool) (base : Val) (rights : Authority) :
    Cpu → List Event → Cpu → Prop where
  | wrapper {s t ev} (path : LinkedReplay (profileWrapperFamily fast base) rights s ev t) :
      ParsingPath fast base rights s ev t
  | parse {s t ev} (path : LinkedReplay (parserFamily fast (parserAddress fast base)) rights s ev t) :
      ParsingPath fast base rights s ev t
  | append {s u t front back} (p : ParsingPath fast base rights s front u)
      (q : ParsingPath fast base rights u back t) : ParsingPath fast base rights s (front ++ back) t

theorem ParsingPath.preserves (path : ParsingPath fast base ra s ev t) : Preserved ra s t := by
  induction path with
  | wrapper p => exact preserved p
  | parse p => exact preserved p
  | append _ _ p q => exact p.trans q

structure ParserStart (fast : Bool) (base : Val) (ra : Authority) (s : Cpu) : Prop where
  code : CodeAuthority (instructions fast) base ra
  image : loaded (instructions fast) base s
  room : ∀ high, ParserRoom fast base ra s high
  link : ∀ high, X86.canonical (parserLink base high) = true
  access : LinkAccess ra s
  invalid : X86.canonical (base + 0x5c3#64) = true
  target : X86.canonical (parserAddress fast base) = true

theorem ParserStart.kept (h : ParserStart fast base ra s) (path : ParsingPath fast base ra s ev t) :
    loaded (instructions fast) base t := by
  have keep {x y : Cpu} {e : List Event} (run : ParsingPath fast base ra x e y)
      (image : loaded (instructions fast) base x) : loaded (instructions fast) base y := by
    induction run with
    | wrapper p => exact p.keeps_code ⟨h.code.code, h.code.separate⟩ image
    | parse p => exact p.keeps_code ⟨h.code.code, h.code.separate⟩ image
    | append _ _ x y => exact y (x image)
  exact keep path h.image

def coefficient (high : Bool) (s : Cpu) :=
  Crypto.BlsFpFromBytes.reference (if high then highBytes (inputBytes s) else lowBytes (inputBytes s))

def parseNext (base : Val) (high : Bool) (s : Cpu) : Val :=
  if (coefficient high s).isSome then parserLink base high + 9#64 else base + 0x5c3#64

def parseDestination (high : Bool) (s : Cpu) := s.regs.get .rsp + (if high then 48#64 else 0#64)

structure Parsed (base : Val) (high : Bool) (origin entry out : Cpu) : Prop where
  pc : out.rip = parseNext base high origin
  live : out.ms = none
  stack : out.regs.get .rsp = origin.regs.get .rsp
  input : out.regs.get .rbx = origin.regs.get .rbx
  output : out.regs.get .rbp = origin.regs.get .rbp
  header : out.regs.get .r12 = origin.regs.get .r12
  frame : ∀ p, ¬(Region.mk (origin.regs.get .rsp - 176#64) 168).Contains p →
    ¬(Region.mk (parseDestination high origin) 48).Contains p → out.mem.read p = entry.mem.read p
  value : ∀ decoded, coefficient high origin = some decoded →
    (readWords (byteView out.mem) (parseDestination high origin)).bytes = decoded

theorem ParserFacts.route (h : ParserFacts s t (parserBytes s))
    (initial : ParserEntry fast base high a s) (exit : Routed (parseSite high) t u) :
    Parsed base high a s u := by
  have pc := h.pc.trans initial.link
  have status : t.regs.get .rax = if (coefficient high a).isSome then 0#64 else 10#64 := by
    rw [h.status, initial.bytes]; rfl
  refine ⟨?_, exit.live, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [exit.pc, pc, status, parseNext]
    cases (coefficient high a).isSome with
    | true => rfl
    | false =>
      change base + BitVec.ofNat 64 (parseSite high).offset + (9#64 + (parseSite high).displacement) =
        base + 0x5c3#64
      rw [BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 (parseSite high).offset), reject_target]
  · rw [exit.registers, h.stack, initial.stack]; bv_omega
  · rw [exit.registers]; exact (h.saved 0).trans initial.input
  · rw [exit.registers]; exact (h.saved 1).trans initial.output
  · rw [exit.registers]; exact (h.saved 2).trans initial.header
  · rw [exit.memory]
    have frame := h.frame
    rw [initial.stack, initial.second,
      show a.regs.get .rsp - 8#64 - 168#64 = a.regs.get .rsp - 176#64 by bv_omega] at frame
    exact frame
  · intro decoded ok
    rw [exit.memory, parseDestination, ← initial.second, ← native_limbs]
    exact h.value decoded (by rw [initial.bytes]; exact ok)

#print axioms ParsingPath.preserves
#print axioms ParserStart.kept
#print axioms ParserFacts.route

end Crypto.BlsG2Uncompress.X86_64
