import Proofs.BlsFinalExponentiation.X86Family

set_option autoImplicit false

namespace Crypto.BlsFinalExponentiation.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (ScalarLeaf linear_pc)
open Crypto.Poly1305.X86_64 (execute_live_before)

structure Placed (start now : Cpu) (auth : Authority) : Prop where
  image : ∀ i : Image, loaded i.bytes (i.address start) now
  execute : ∀ i : Image, CodeAuthority i.bytes (i.address start) auth

def decodeAt (off : Nat) := Crypto.X86_64.FieldReplay.decodeAt decodeChunk (instructions hasADX) off

theorem step_at {start curr : Cpu} {a : Authority} {offset : Nat} {i : Instr} {data : List DataAccess}
    (placed : Placed start curr a) (live : curr.ms = none)
    (pc : curr.rip = start.rip + BitVec.ofNat 64 offset) (fits : offset < 2 ^ 64)
    (bound : offset + i.len ≤ byteLength (instructions hasADX)) (decoded : decodeAt offset = some i)
    (form : WrapperForm i) (seen : observed curr i = some data)
    (grants : ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
      if access.write then a.writable p else a.readable p) :
    LinkedReplay (wrapperFamily start.rip) a curr [(curr.rip, i, data)] (step i curr) := by
  have fetched := fetch_loaded (placed.image .wrapper) pc fits decoded
  have permitted : PermittedAccesses a curr i data := by
    refine ⟨?_, grants⟩
    intro p hit
    obtain ⟨j, inside, atAddress⟩ := hit
    change j < i.len at inside
    have inImage : offset + j < byteLength (instructions hasADX) := by omega
    have auth := (placed.execute .wrapper).code (offset + j) inImage
    change p = curr.rip + BitVec.ofNat 64 j at atAddress
    rw [atAddress, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact auth
  exact .step (r := ()) live fetched form seen permitted (.nil _)

theorem LinkedReplay.placed {start curr out : Cpu} {a : Authority} {events : List Event}
    (run : LinkedReplay (wrapperFamily start.rip) a curr events out)
    (before : Placed start curr a) : Placed start out a :=
  ⟨fun image => run.keeps_code (before.execute image) (before.image image), before.execute⟩



/-- Inputs to replaying a native fragment. The current address is checked even
for control transfers. Grants and observation lists come from the current CPU. -/
inductive Ready (start : Cpu) (a : Authority) : Cpu → List Instr → Prop where
  | nil (s : Cpu) : Ready start a s []
  | cons {s : Cpu} {i : Instr} {tail : List Instr} {data : List DataAccess} (offset : Nat)
      (live : s.ms = none) (pc : s.rip = start.rip + BitVec.ofNat 64 offset)
      (fits : offset < 2 ^ 64) (image : offset + i.len ≤ byteLength (instructions hasADX))
      (bound : decodeAt offset = some i) (shape : WrapperForm i)
      (seen : observed s i = some data)
      (grants : ∀ access ∈ data, ∀ p, DataByte access p → canonical p = true ∧
        if access.write then a.writable p else a.readable p)
      (after : Ready start a (step i s) tail) : Ready start a s (i :: tail)

def observations : List Instr → Cpu → List Event
  | [], _ => []
  | i :: rest, s =>
      (s.rip, i, (observed s i).getD []) :: observations rest (step i s)

theorem observations_append (a b : List Instr) (s : Cpu) :
    observations (a ++ b) s = observations a s ++ observations b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [List.cons_append, observations, execute, List.foldl_cons, ih]

@[simp] theorem observations_length (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp [observations, ih]

theorem replay_exact {start curr : Cpu} {a : Authority} {ops : List Instr}
    (ready : Ready start a curr ops) (placed : Placed start curr a) :
    LinkedReplay (wrapperFamily start.rip) a curr (observations ops curr) (execute ops curr) := by
  induction ready with
  | nil => exact .nil _
  | cons off live pc fits bound decoded form seen grants _ ih =>
    have one := step_at placed live pc fits bound decoded form seen grants
    have later := ih (LinkedReplay.placed one placed)
    simp only [observations, seen, Option.getD_some]
    exact one.append later

def Grants (a : Authority) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: rest, s =>
      (∃ accesses : List DataAccess, observed s i = some accesses ∧
        ∀ access ∈ accesses, ∀ p, DataByte access p → canonical p = true ∧
          if access.write then a.writable p else a.readable p) ∧
      Grants a rest (step i s)

theorem scalar_ready {start s : Cpu} {a : Authority} {off : Nat} {ops : List Instr}
    (checked : checkFragment (instructions hasADX) off ops = true)
    (pc : s.rip = start.rip + BitVec.ofNat 64 off)
    (granted : Grants a ops s) (finished : (execute ops s).ms = none) :
    Ready start a s ops := by
  induction ops generalizing s off with
  | nil => exact .nil _
  | cons i rest ih =>
    simp only [checkFragment, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨decoded,bound,fits⟩,valid⟩,straight⟩,later⟩ := checked
    obtain ⟨⟨data, seen, allowed⟩, remainder⟩ := granted
    have scalar : ScalarLeaf i := by
      obtain ⟨⟨kind, form⟩, _⟩ := Option.isSome_iff_exists.mp valid
      exact ⟨kind, form⟩
    have live := execute_live_before (i :: rest) s finished
    refine .cons off live pc fits bound decoded (.scalar scalar) seen allowed ?_
    cases rest with
    | nil => exact .nil _
    | cons j js =>
      have next := execute_live_before (j :: js) (step i s) finished
      have advances := linear_pc scalar live next (by simpa using straight)
      rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add] at advances
      exact ih later advances remainder finished

def callee (site : Site) (base : Val) := base + BitVec.ofInt 64 (Op.x86Delta hasADX site.op)

def resume (offset : Nat) (base : Val) := base + BitVec.ofNat 64 (offset + 5)

def callState (site : Site) (offset : Nat) (base : Val) (s : Cpu) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.get .rsp - 8#64)
    mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (resume offset base)
    rip := callee site base}

theorem call_effect (site : Site) (offset : Nat) (base : Val) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = base + BitVec.ofNat 64 offset)
    (valid : canonical (callee site base) = true) :
    step (call hasADX site offset) s = callState site offset base s := by
  have target : s.rip + 5#64 + BitVec.ofInt 64 (Op.x86Delta hasADX site.op - offset - 5) =
      callee site base := by
    rw [pc, callee]
    simp only [BitVec.add_assoc]
    rw [← BitVec.ofInt_natCast]
    change base + (BitVec.ofInt 64 (offset : Int) + (BitVec.ofInt 64 5 +
      BitVec.ofInt 64 (Op.x86Delta hasADX site.op - ↑offset - 5))) = _
    rw [← BitVec.ofInt_add, ← BitVec.ofInt_add]
    congr 2
    omega
  have back : s.rip + 5#64 = resume offset base := by
    rw [pc, resume, BitVec.ofNat_add, BitVec.add_assoc]
  have canonicalTarget : canonical
    (s.rip + 5#64 + BitVec.ofInt 64 (Op.x86Delta hasADX site.op - offset - 5)) = true :=
    target ▸ valid
  rw [call, step_call_rel _ live canonicalTarget, callState, target, back]
  rfl

end Crypto.BlsFinalExponentiation.X86_64
