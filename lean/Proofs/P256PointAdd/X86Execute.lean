import Proofs.P256PointAdd.X86Linked

namespace Crypto.P256.PointAdd.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.P256.PointLoad.X86_64 (fieldCode fieldRead)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open EthLib.Cryptography.Secp256r1 (Montgomery)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

/-- Resources used by the argument and leaf instructions at one call site. -/
structure CallGrants (base : Val) (a : Authority) (i : CallIndex) (s : Cpu) : Prop where
  site : s.rip = base + BitVec.ofNat 64 (argumentOffset i)
  live : s.ms = none
  target : canonical (branchTarget base i) = true
  returns : canonical (base + BitVec.ofNat 64 (linkOffset i)) = true
  parentImage : Crypto.X86_64.FieldReplay.loaded image base s
  parentExec : CodeAuthority image base a
  call : PermittedAccesses a (execute (arguments (operation i)) s) (jump i)
    (callEvent i (execute (arguments (operation i)) s)).2.2
  childImage : Crypto.X86_64.LocalReplay.loaded (fieldImage (operation i).kind) (branchTarget base i) (entered i s)
  childExec : CodeAuthority (fieldImage (operation i).kind) (branchTarget base i) a
  childData : Crypto.X86_64.LocalReplay.DataGrants a (fieldCode (operation i).kind) (entered i s)
  operands : fieldInputs (operation i).kind (entered i s)
  geometry : SlotGeometry s
  childStack : ChildStack i s
  modulus : (fieldRead (entered i s) .rcx).value = prime

def ArithmeticGrants (base : Val) (a : Authority) : List CallIndex → Cpu → Prop
  | [], _ => True
  | i :: tail, s => CallGrants base a i s ∧ ArithmeticGrants base a tail (performed i s)

def callTrace (i : CallIndex) (s : Cpu) : List Event :=
  parentTrace (arguments (operation i)) s ++ [callEvent i (execute (arguments (operation i)) s)] ++
    Crypto.X86_64.LocalReplay.observe (fieldCode (operation i).kind) (entered i s)

def arithmeticTrace : List CallIndex → Cpu → List Event
  | [], _ => []
  | i :: rest, s => callTrace i s ++ arithmeticTrace rest (performed i s)

theorem execute_calls {base : Val} {a : Authority} (indices : List CallIndex) (s : Cpu)
    (work : ArithmeticGrants base a indices s) :
    ∃ t, CallSequence base a indices s t ∧ LinkedReplay (family base) a s (arithmeticTrace indices s) t := by
  induction indices generalizing s with
  | nil => exact ⟨s, .nil s, .nil s⟩
  | cons i tail ih =>
    obtain ⟨current, after⟩ := work
    obtain ⟨argsEvents, args⟩ := argument_replay i current.site current.parentImage current.parentExec current.live
    have prepared := prepare (operation i) s current.live
    have entry := entered_effect base i s current.live current.site current.target
    obtain ⟨branch, bodyEvents, words, body, effect, _⟩ :=
      linked_field_call i current.site current.live current.target current.returns current.parentImage
        current.childImage current.childExec current.childData current.operands
    have head := (parent_linked args).append (call_linked i prepared.live branch current.call)
    have child := field_linked (base := base) (op := (operation i).kind) body
    obtain ⟨t, rest, tailPath⟩ := ih _ after
    have observedParent := parent_trace args
    have observedBody := body.observes
    refine ⟨t, .cons entry branch current.geometry current.childStack current.operands current.returns
      current.modulus body effect rest, ?_⟩
    rw [arithmeticTrace, callTrace, ← observedParent, ← observedBody]
    exact (head.append child).append tailPath

theorem execute_arithmetic {base : Val} {a : Authority} (s : Cpu) (first second : Point Montgomery)
    (work : ArithmeticGrants base a (List.finRange 43) s)
    (firstX : values s 0 = first.x.raw.val) (firstY : values s 1 = first.y.raw.val)
    (firstZ : values s 2 = first.z.raw.val) (secondX : values s 3 = second.x.raw.val)
    (secondY : values s 4 = second.y.raw.val) (secondZ : values s 5 = second.z.raw.val)
    (b : values s 14 = coefficient.raw.val) :
    ∃ t events, CallSequence base a (List.finRange 43) s t ∧ LinkedReplay (family base) a s events t ∧
      finish (values t) = ⟨(reference first second).x.raw.val, (reference first second).y.raw.val, (reference first second).z.raw.val⟩ := by
  obtain ⟨t, run, path⟩ := execute_calls (List.finRange 43) s work
  exact ⟨t, _, run, path, linked_schedule first second run firstX firstY firstZ secondX secondY secondZ b⟩

end Crypto.P256.PointAdd.X86_64
