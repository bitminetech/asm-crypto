import Proofs.BlsFpSqrt.X86StandardEntry
import Proofs.X86_64.FieldReplay

namespace Crypto.BlsFpSqrt.X86_64.Standard

open X86
open Crypto.X86_64.FieldReplay (decodeAt fetch loaded fetch_loaded)
open Crypto.BlsFpSqrt.X86_64 (decodeChunk)

abbrev Site := Fin 2

def instructions (fast : Bool) : List (Array UInt8) :=
  if fast then Crypto.BlsFpSqrt.Standard.x86ADXInstructions else Crypto.BlsFpSqrt.Standard.x86Instructions

def siteOffset (i : Site) : Nat := Crypto.BlsFpSqrt.Standard.x86CallSites[i.val]!

def targetDelta (fast : Bool) (i : Site) : Int :=
  if fast then (if i = 0 then Crypto.BlsFpSqrt.Standard.x86ADXPowDelta else Crypto.BlsFpSqrt.Standard.x86ADXMulDelta)
  else (if i = 0 then Crypto.BlsFpSqrt.Standard.x86PowDelta else Crypto.BlsFpSqrt.Standard.x86MulDelta)

def calleeBase (fast : Bool) (base : Val) (i : Site) : Val := base + BitVec.ofInt 64 (targetDelta fast i)
def displacement (fast : Bool) (i : Site) : Val := BitVec.ofInt 64 (targetDelta fast i - (Int.ofNat (siteOffset i) + 5))
def call (fast : Bool) (i : Site) : Instr := ⟨.call (.rel (displacement fast i)), 5⟩
def callAddress (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 (siteOffset i)
def returnAddress (base : Val) (i : Site) : Val := callAddress base i + 5#64
def innerStack (s : Cpu) : Val := s.regs.get .rsp - 8#64

set_option maxRecDepth 16000 in
private theorem exact_sites : ∀ (fast : Bool) (i : Site),
    decodeAt decodeChunk (instructions fast) (siteOffset i) = some (call fast i) ∧ siteOffset i < 2 ^ 64 ∧
      BitVec.ofNat 64 (siteOffset i) + 5#64 + displacement fast i = BitVec.ofInt 64 (targetDelta fast i) := by
  decide +kernel

theorem fetch_call {fast : Bool} {base : Val} {s : Cpu} (i : Site) (pc : s.rip = callAddress base i)
    (loadedImage : loaded (instructions fast) base s) : fetch decodeChunk (instructions fast) base s = some (call fast i) :=
  fetch_loaded loadedImage pc (exact_sites fast i).2.1 (exact_sites fast i).1

def entryState (fast : Bool) (base : Val) (i : Site) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (innerStack s)
           mem := s.mem.writeSize .q (innerStack s) (returnAddress base i)
           rip := calleeBase fast base i }

theorem call_effect (fast : Bool) (i : Site) {base : Val} {s : Cpu} (pc : s.rip = callAddress base i)
    (live : s.ms = none) (target : canonical (calleeBase fast base i) = true) :
    step (call fast i) s = entryState fast base i s := by
  have destination : s.rip + 5#64 + displacement fast i = calleeBase fast base i := by
    rw [pc, callAddress, calleeBase]
    simp only [BitVec.add_assoc]
    have same := (exact_sites fast i).2.2
    rw [BitVec.add_assoc] at same
    rw [same]
  have returnTo : s.rip + 5#64 = returnAddress base i := by rw [pc, returnAddress]
  rw [call, step_call_rel _ live (destination.symm ▸ target)]
  have relocated := destination
  rw [returnTo] at relocated
  simp [entryState, innerStack, returnTo, relocated]

theorem power_entry (fast : Bool) (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (calleeBase fast s.rip 0) = true) :
    let out := step (call fast 0) (entered s)
    out.rip = calleeBase fast s.rip 0 ∧
    out.regs.get .rdi = s.regs.get .rdi ∧
    out.regs.get .rsi = s.rip + 70104#64 ∧
    out.regs.get .rdx = s.regs.get .rsp - 152#64 ∧
    out.regs.get .rsp = s.regs.get .rsp - 160#64 := by
  have ready := prepare s live
  have atCall : (entered s).rip = callAddress s.rip 0 := by
    simpa [callAddress, siteOffset, Crypto.BlsFpSqrt.Standard.x86CallSites] using ready.pc
  dsimp only
  rw [call_effect fast 0 atCall ready.live canonicalTarget]
  simp (config := {decide := true}) [entryState, innerStack, Regs.get_set_ne,
    ready.input, ready.power, ready.candidate, ready.stack, BitVec.sub_sub]

end Crypto.BlsFpSqrt.X86_64.Standard
