import Proofs.BlsFpInverse.X86Invocation
import Proofs.BlsFpMul.X86Replay
import Proofs.X25519Invert.X86Linked

namespace Crypto.BlsFpInverse.X86_64

open X86
open Crypto.BlsFpSqrt.X86_64 (decodeChunk)
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.X86_64.FieldReplay (decodeAt fetch loaded fetch_loaded)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X25519.Invert.X86_64 (LinkedForm)

abbrev Site := Fin 1

def siteOffset (i : Site) : Nat := x86CallSite

def targetDelta (i : Site) : Int := x86PowDelta

def calleeBase (base : Val) (i : Site) : Val :=
  base + BitVec.ofInt 64 (targetDelta i)

def displacement (i : Site) : Val := BitVec.ofInt 64 (targetDelta i - (Int.ofNat (siteOffset i) + 5))

def call (i : Site) : Instr := ⟨.call (.rel (displacement i)), 5⟩

def callAddress (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 (siteOffset i)

def returnAddress (base : Val) (i : Site) : Val := callAddress base i + 5#64

def innerStack (s : Cpu) : Val := s.regs.get .rsp - 8#64

def callEvents (i : Site) (s : Cpu) : Event :=
  (s.rip, call i, [⟨true, innerStack s, 8⟩])

set_option maxRecDepth 16000 in
private theorem exact_sites : ∀ i : Site,
    decodeAt decodeChunk x86Instructions (siteOffset i) = some (call i) ∧ siteOffset i < 2 ^ 64 ∧
      BitVec.ofNat 64 (siteOffset i) + 5#64 + displacement i = BitVec.ofInt 64 (targetDelta i) := by decide +kernel

theorem fetch_call {base : Val} {s : Cpu} (i : Site) (pc : s.rip = callAddress base i)
    (loadedImage : loaded x86Instructions base s) : fetch decodeChunk x86Instructions base s = some (call i) :=
  fetch_loaded loadedImage pc (exact_sites i).2.1 (exact_sites i).1

def entryState (base : Val) (i : Site) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (innerStack s)
           mem := s.mem.writeSize .q (innerStack s) (returnAddress base i)
           rip := calleeBase base i }

set_option maxRecDepth 10000 in
theorem call_effect (i : Site) {base : Val} {s : Cpu} (pc : s.rip = callAddress base i)
    (live : s.ms = none) (target : canonical (calleeBase base i) = true) :
    step (call i) s = entryState base i s := by
  have destination : s.rip + 5#64 + displacement i = calleeBase base i := by
    rw [pc, callAddress, calleeBase]
    simp only [BitVec.add_assoc]
    have same := (exact_sites i).2.2
    rw [BitVec.add_assoc] at same
    rw [same]
  have returnTo : s.rip + 5#64 = returnAddress base i := by rw [pc, returnAddress]
  rw [call, step_call_rel _ live (destination.symm ▸ target)]
  have relocated := destination
  rw [returnTo] at relocated
  simp [entryState, innerStack, returnTo, relocated]

theorem call_form (i : Site) : LinkedForm (call i) := .directCall _ rfl

theorem call_restores_address (i : Site) (base : Val) (s : Cpu) :
    (entryState base i s).rip = calleeBase base i ∧ (entryState base i s).regs.get .rsp = innerStack s := by
  exact ⟨rfl, by simp [entryState, Regs.get_set_same]⟩

end Crypto.BlsFpInverse.X86_64
