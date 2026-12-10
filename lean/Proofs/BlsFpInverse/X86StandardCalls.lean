import Proofs.BlsFpInverse.X86StandardInvocation
import Proofs.BlsFpMul.X86Replay
import Proofs.X25519Invert.X86Linked

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event MemoryEffect)
open Crypto.X86_64.FieldReplay (decodeAt fetch loaded fetch_loaded)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.X25519.Invert.X86_64 (LinkedForm)

abbrev Site := Fin 1

def siteOffset (_ : Site) : Nat := 30

def targetDelta (fast : Bool) (_ : Site) : Int := powDelta fast

def calleeBase (fast : Bool) (base : Val) (i : Site) : Val :=
  base + BitVec.ofInt 64 (targetDelta fast i)

def displacement (fast : Bool) (i : Site) : Val := BitVec.ofInt 64 (targetDelta fast i - (Int.ofNat (siteOffset i) + 5))

def call (fast : Bool) (i : Site) : Instr := ⟨.call (.rel (displacement fast i)), 5⟩

def callAddress (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 (siteOffset i)

def returnAddress (base : Val) (i : Site) : Val := callAddress base i + 5#64

def innerStack (s : Cpu) : Val := s.regs.get .rsp - 8#64

def callEvents (fast : Bool) (i : Site) (s : Cpu) : Event :=
  (s.rip, call fast i, [⟨true, innerStack s, 8⟩])

set_option maxRecDepth 16000 in
private theorem exact_sites (fast : Bool) : ∀ i : Site,
    decodeAt decodeChunk (instructions fast) (siteOffset i) = some (call fast i) ∧ siteOffset i < 2 ^ 64 ∧
      BitVec.ofNat 64 (siteOffset i) + 5#64 + displacement fast i = BitVec.ofInt 64 (targetDelta fast i) := by cases fast <;> decide +kernel

theorem fetch_call {fast : Bool} {base : Val} {s : Cpu} (i : Site) (pc : s.rip = callAddress base i)
    (loadedImage : loaded (instructions fast) base s) : fetch decodeChunk (instructions fast) base s = some (call fast i) :=
  fetch_loaded loadedImage pc (exact_sites fast i).2.1 (exact_sites fast i).1

def entryState (fast : Bool) (base : Val) (i : Site) (s : Cpu) : Cpu :=
  { s with regs := s.regs.set .rsp (innerStack s)
           mem := s.mem.writeSize .q (innerStack s) (returnAddress base i)
           rip := calleeBase fast base i }

set_option maxRecDepth 10000 in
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

theorem call_form (fast : Bool) (i : Site) : LinkedForm (call fast i) := .directCall _ rfl

theorem call_restores_address (i : Site) (fast : Bool) (base : Val) (s : Cpu) :
    (entryState fast base i s).rip = calleeBase fast base i ∧ (entryState fast base i s).regs.get .rsp = innerStack s := by
  exact ⟨rfl, by simp [entryState, Regs.get_set_same]⟩

end Crypto.BlsFpInverse.X86_64.Standard
