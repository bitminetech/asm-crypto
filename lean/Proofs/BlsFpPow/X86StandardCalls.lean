import Proofs.BlsFpPow.X86StandardCode
import Proofs.BlsFpPow.X86Control
import Proofs.BlsFpMul.X86Replay
import Proofs.X25519Invert.X86Linked

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.X86_64.FieldReplay (decodeAt fetch loaded fetch_loaded)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X25519.Invert.X86_64 (LinkedForm)

abbrev Site := Fin 6

def instructions (accelerated : Bool) : List (Array UInt8) :=
  if accelerated then Crypto.BlsFpPow.Standard.x86ADXInstructions else Crypto.BlsFpPow.Standard.x86Instructions

def mulDelta (accelerated : Bool) : Int :=
  if accelerated then Crypto.BlsFpPow.Standard.x86ADXMulDelta else Crypto.BlsFpPow.Standard.x86MulDelta


def siteOffset (i : Site) : Nat := Crypto.BlsFpPow.Standard.x86CallSites[i.val]!

def calleeBase (accelerated : Bool) (base : Val) : Val := base + BitVec.ofInt 64 (mulDelta accelerated)

def displacement (accelerated : Bool) (i : Site) : Val := BitVec.ofInt 64 (mulDelta accelerated - (Int.ofNat (siteOffset i) + 5))

def call (accelerated : Bool) (i : Site) : Instr := ⟨.call (.rel (displacement accelerated i)), 5⟩

def callAddress (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 (siteOffset i)

def returnAddress (base : Val) (i : Site) : Val := callAddress base i + 5#64

def innerStack (s : Cpu) : Val := s.regs.get .rsp - 8#64

def callEvents (accelerated : Bool) (i : Site) (s : Cpu) : Event :=
  (s.rip, call accelerated i, [⟨true, innerStack s, 8⟩])

set_option maxRecDepth 16000 in
private theorem exact_sites (accelerated : Bool) : ∀ i : Site,
    decodeAt decodeChunk (instructions accelerated) (siteOffset i) = some (call accelerated i) ∧ siteOffset i < 2 ^ 64 ∧
      BitVec.ofNat 64 (siteOffset i) + 5#64 + displacement accelerated i = BitVec.ofInt 64 (mulDelta accelerated) := by cases accelerated <;> decide +kernel

theorem fetch_call (accelerated : Bool) {base : Val} {s : Cpu} (i : Site) (pc : s.rip = callAddress base i)
    (loadedImage : loaded (instructions accelerated) base s) : fetch decodeChunk (instructions accelerated) base s = some (call accelerated i) :=
  fetch_loaded loadedImage pc (exact_sites accelerated i).2.1 (exact_sites accelerated i).1

def entryState (accelerated : Bool) (base : Val) (i : Site) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (innerStack s)
           mem := s.mem.writeSize .q (innerStack s) (returnAddress base i)
           rip := calleeBase accelerated base }

set_option maxRecDepth 10000 in
theorem call_effect (accelerated : Bool) (i : Site) {base : Val} {s : Cpu} (pc : s.rip = callAddress base i)
    (live : s.ms = none) (target : canonical (calleeBase accelerated base) = true) :
    step (call accelerated i) s = entryState accelerated base i s := by
  have destination : s.rip + 5#64 + displacement accelerated i = calleeBase accelerated base := by
    rw [pc, callAddress, calleeBase]
    simp only [BitVec.add_assoc]
    have same := (exact_sites accelerated i).2.2
    rw [BitVec.add_assoc] at same
    rw [same]
  have returnTo : s.rip + 5#64 = returnAddress base i := by rw [pc, returnAddress]
  rw [call, step_call_rel _ live (destination.symm ▸ target)]
  have relocated := destination
  rw [returnTo] at relocated
  simp [entryState, innerStack, returnTo, relocated]

theorem call_form (accelerated : Bool) (i : Site) : LinkedForm (call accelerated i) := .directCall _ rfl

theorem call_restores_address (accelerated : Bool) (i : Site) (base : Val) (s : Cpu) :
    (entryState accelerated base i s).rip = calleeBase accelerated base ∧ (entryState accelerated base i s).regs.get .rsp = innerStack s := by
  exact ⟨rfl, by simp [entryState, Regs.get_set_same]⟩

end Crypto.BlsFpPow.X86_64.Standard
